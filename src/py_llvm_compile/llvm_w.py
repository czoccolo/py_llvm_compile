# Copyright (C) 2009 Corrado Zoccolo

# This file is part of py_llvm_compile.

# py_llvm_compile is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.

# py_llvm_compile is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.

# You should have received a copy of the GNU General Public License
# along with py_llvm_compile.  If not, see <http://www.gnu.org/licenses/>.

import ctypes
import llvmlite.binding as llvm
import llvmlite.ir as ir


class Type:
    @staticmethod
    def int(bits=32):
        return ir.IntType(bits)

    @staticmethod
    def float():
        return ir.FloatType()

    @staticmethod
    def double():
        return ir.DoubleType()

    @staticmethod
    def void():
        return ir.VoidType()

    @staticmethod
    def pointer(pointee):
        return ir.PointerType(pointee)

    @staticmethod
    def array(element, count):
        return ir.ArrayType(element, count)

    @staticmethod
    def struct(types):
        return ir.LiteralStructType(types)

    @staticmethod
    def function(return_type, arg_types):
        return ir.FunctionType(return_type, arg_types)


llvm.initialize_native_target()
llvm.initialize_native_asmprinter()

__target = llvm.Target.from_default_triple()
__target_machine = __target.create_target_machine()

__llvm_module = ir.Module(name='llvm_module')
__llvm_module.triple = llvm.get_default_triple()
__llvm_module.data_layout = str(__target_machine.target_data)

__constant_cache = {}
__function_cache = {}
__struct_ctypes_cache = {}
__engines = []
__last_optimized_ir = None


def llvm_intrinsic(which, *types):
    return __llvm_module.declare_intrinsic(which, list(types))


def llvm_create_global_constant(llvm_v):
    n = str(llvm_v)
    if n in __constant_cache:
        return __constant_cache[n]
    name = __llvm_module.get_unique_name('const_$')
    v = ir.GlobalVariable(__llvm_module, llvm_v.type, name=name)
    v.initializer = llvm_v
    v.global_constant = True
    v.linkage = 'internal'
    __constant_cache[n] = v
    return v


def llvm_add_function(sig, name):
    return ir.Function(__llvm_module, sig, name=name)


def llvm_get_function(sig, name):
    fun = __llvm_module.globals.get(name)
    if fun is None:
        return None
    if sig != llvm_type_fun(fun.type):
        raise TypeError('Wrong signature for function ' + name)
    return fun


def llvm_get_or_insert_function(sig, name):
    fun = llvm_get_function(sig, name)
    if fun is not None:
        return fun
    return llvm_add_function(sig, name)


def llvm_function(sig, name, key, internal=False, unique=False):
    if key in __function_cache:
        return __function_cache[key]
    if internal or unique:
        unique_name = __llvm_module.get_unique_name(name)
        f = llvm_add_function(sig, unique_name)
        if internal:
            f.linkage = 'internal'
    else:
        f = llvm_get_function(sig, name)
        if f is None:
            f = llvm_add_function(sig, name)
    __function_cache[key] = f
    return f


def llvm_remove_function(fun, key=None):
    __llvm_module.globals.pop(fun.name, None)
    if key is not None and __function_cache.get(key) is fun:
        __function_cache.pop(key, None)


def llvm_opt_function(f):
    # Module-level optimization is applied during JIT compilation via LLVM's
    # new pass manager pipeline.
    pass


def _jit_compile_function(llvm_fun):
    global __last_optimized_ir
    llvm_mod = llvm.parse_assembly(str(__llvm_module))
    llvm_mod.verify()

    pto = llvm.create_pipeline_tuning_options(speed_level=2)
    pb = llvm.create_pass_builder(__target_machine, pto)
    mpm = pb.getModulePassManager()
    mpm.run(llvm_mod, pb)

    __last_optimized_ir = str(llvm_mod)

    ee = llvm.create_mcjit_compiler(llvm_mod, __target_machine)
    ee.finalize_object()
    __engines.append(ee)

    addr = ee.get_function_address(llvm_fun.name)
    if addr == 0:
        raise RuntimeError(f'Failed to resolve JIT address for function {llvm_fun.name!r}')
    return addr


def llvm_dump_module():
    if __last_optimized_ir is not None:
        print(__last_optimized_ir)
    else:
        print(__llvm_module)


def llvm_type(py_t, py_v=None):
    if issubclass(py_t, bool):
        return Type.int(1)
    if issubclass(py_t, int):
        if py_v is not None and not (-(1 << 31) <= py_v < (1 << 31)):
            return Type.int(64)
        return Type.int(32)
    if issubclass(py_t, float):
        return Type.double()
    if issubclass(py_t, str):
        return Type.array(Type.int(8), len(py_v.encode('utf-8')) + 1)
    if issubclass(py_t, bytes):
        return Type.array(Type.int(8), len(py_v) + 1)
    return Type.void()


def llvm_is_int(llvm_t):
    return isinstance(llvm_t, ir.IntType)


def llvm_is_number(llvm_t):
    return isinstance(llvm_t, (ir.IntType, ir.FloatType, ir.DoubleType))


def llvm_is_array(llvm_t):
    return isinstance(llvm_t, ir.ArrayType)


def llvm_is_pointer(llvm_t):
    return isinstance(llvm_t, (ir.ArrayType, ir.PointerType))


def llvm_type_fun(llvm_t):
    if isinstance(llvm_t, ir.PointerType):
        llvm_t = llvm_t.pointee
    if not isinstance(llvm_t, ir.FunctionType):
        raise TypeError('Not a function')
    return llvm_t


def llvm_type_elem(llvm_st):
    if isinstance(llvm_st, ir.ArrayType):
        return llvm_st.element
    if isinstance(llvm_st, ir.PointerType):
        return llvm_st.pointee
    return Type.void()


def llvm_type_promote(llvm_t1, llvm_t2):
    if llvm_t1 == llvm_t2:
        return llvm_t1
    if llvm_is_int(llvm_t1) and llvm_is_int(llvm_t2):
        return llvm_t1 if llvm_t1.width >= llvm_t2.width else llvm_t2
    if llvm_is_number(llvm_t1) and llvm_is_number(llvm_t2):
        return Type.double()
    if llvm_is_array(llvm_t1) and llvm_is_array(llvm_t2) and llvm_t1.count == llvm_t2.count:
        return Type.array(llvm_type_promote(llvm_t1.element, llvm_t2.element), llvm_t1.count)
    if llvm_is_pointer(llvm_t1) and llvm_is_pointer(llvm_t2):
        return Type.pointer(llvm_type_promote(llvm_type_elem(llvm_t1), llvm_type_elem(llvm_t2)))
    return Type.void()


def llvm_type_apply(llvm_t, *llvm_ts):
    llvm_t = llvm_type_fun(llvm_t)
    if len(llvm_ts) != len(llvm_t.args):
        raise TypeError('Wrong number of argument in function call')
    return llvm_t.return_type


def ctypes_type(llvm_t):
    if llvm_is_int(llvm_t):
        if llvm_t.width == 1:
            return ctypes.c_bool
        if llvm_t.width <= 8:
            return ctypes.c_int8
        if llvm_t.width <= 16:
            return ctypes.c_int16
        if llvm_t.width <= 32:
            return ctypes.c_int32
        return ctypes.c_int64
    if isinstance(llvm_t, ir.FloatType):
        return ctypes.c_float
    if isinstance(llvm_t, ir.DoubleType):
        return ctypes.c_double
    if llvm_is_pointer(llvm_t):
        if llvm_type_elem(llvm_t) == Type.int(8):
            return ctypes.c_char_p
        return ctypes.c_void_p
    if isinstance(llvm_t, ir.LiteralStructType):
        key = tuple(llvm_t.elements)
        if key not in __struct_ctypes_cache:
            fields = [(f'f{i}', ctypes_type(el)) for i, el in enumerate(key)]
            __struct_ctypes_cache[key] = type(f'LLVMStruct_{len(__struct_ctypes_cache)}', (ctypes.Structure,), {'_fields_': fields})
        return __struct_ctypes_cache[key]
    if isinstance(llvm_t, ir.VoidType):
        return None
    raise TypeError('Cannot convert llvm type ' + str(llvm_t) + ' to ctypes')


def _to_ctypes_arg(llvm_t, py_v):
    if llvm_t == Type.pointer(Type.int(8)):
        if isinstance(py_v, str):
            return py_v.encode('utf-8')
        return py_v
    if llvm_is_pointer(llvm_t):
        if isinstance(py_v, (ctypes.Array, ctypes._Pointer)):
            return ctypes.cast(py_v, ctypes.c_void_p)
        return py_v
    return py_v


def _from_ctypes_result(llvm_t, res):
    if llvm_t == Type.pointer(Type.int(8)):
        if isinstance(res, bytes):
            return res.decode('utf-8')
        return res
    if isinstance(llvm_t, ir.LiteralStructType):
        return tuple(
            _from_ctypes_result(el_t, getattr(res, f'f{i}'))
            for i, el_t in enumerate(llvm_t.elements)
        )
    if llvm_is_pointer(llvm_t):
        try:
            rt = llvm_type_fun(llvm_t)
        except TypeError:
            return res
        return llvm_funptr(rt, res)
    return res


def llvm_rt_value(llvm_t, py_v):
    if llvm_is_int(llvm_t):
        return ir.Constant(llvm_t, int(py_v))
    if llvm_is_number(llvm_t):
        return ir.Constant(llvm_t, float(py_v))
    if isinstance(llvm_t, ir.ArrayType) and llvm_t.element == Type.int(8):
        raw = py_v.encode('utf-8') if isinstance(py_v, str) else py_v
        raw = raw + b'\x00'
        return ir.Constant(ir.ArrayType(Type.int(8), len(raw)), bytearray(raw))
    raise NotImplementedError()


def llvm_funptr(llvm_t, ptr):
    cproto = ctypes.CFUNCTYPE(
        ctypes_type(llvm_t.return_type),
        *(ctypes_type(t) for t in llvm_t.args),
    )
    cfunc = cproto(ptr)
    arg_types = tuple(llvm_t.args)
    ret_type = llvm_t.return_type

    def wrapper(*args):
        cargs = [_to_ctypes_arg(t, a) for t, a in zip(arg_types, args)]
        res = cfunc(*cargs)
        return _from_ctypes_result(ret_type, res)

    return wrapper


class enhanced_builder(ir.IRBuilder):
    @staticmethod
    def new(basic_block):
        return enhanced_builder(basic_block)

    def coerce(self, llvm_t, llvm_v, name=''):
        if llvm_t == llvm_v.type:
            return llvm_v
        if llvm_is_int(llvm_t) and llvm_t.width == 1:
            return self.cmp('ne', llvm_v, llvm_rt_value(llvm_v.type, 0), name)
        if llvm_is_int(llvm_t):
            if llvm_is_int(llvm_v.type):
                if llvm_v.type.width <= llvm_t.width:
                    return self.sext(llvm_v, llvm_t, name=name)
                else:
                    return self.trunc(llvm_v, llvm_t, name=name)
            if llvm_is_number(llvm_v.type):
                return self.fptosi(llvm_v, llvm_t, name=name)
            return llvm_v
        if llvm_is_number(llvm_t):
            if llvm_is_int(llvm_v.type):
                return self.sitofp(llvm_v, llvm_t, name=name)
            if llvm_is_number(llvm_v.type):
                if isinstance(llvm_t, ir.DoubleType) and isinstance(llvm_v.type, ir.FloatType):
                    return self.fpext(llvm_v, llvm_t, name=name)
                if isinstance(llvm_t, ir.FloatType) and isinstance(llvm_v.type, ir.DoubleType):
                    return self.fptrunc(llvm_v, llvm_t, name=name)
            return llvm_v
        if isinstance(llvm_t, ir.PointerType) and isinstance(llvm_v.type, ir.ArrayType):
            if isinstance(llvm_v, ir.Constant):
                llvm_v = llvm_create_global_constant(llvm_v)
            zero = llvm_rt_value(Type.int(32), 0)
            return self.gep(llvm_v, [zero, zero], name=name)
        raise TypeError('Cannot convert ' + str(llvm_v.type) + ' to ' + str(llvm_t))

    def neg(self, llvm_v, name=''):
        if llvm_is_int(llvm_v.type):
            return super().neg(llvm_v, name=name)
        if llvm_is_number(llvm_v.type):
            return self.fneg(llvm_v, name=name)
        raise NotImplementedError()

    def abs(self, llvm_v, name=''):
        if llvm_is_int(llvm_v.type):
            neg_v = self.neg(llvm_v)
            pos = self.icmp_signed('>=', llvm_v, ir.Constant(llvm_v.type, 0))
            return self.select(pos, llvm_v, neg_v, name=name)
        if llvm_is_number(llvm_v.type):
            neg_v = self.neg(llvm_v)
            pos = self.fcmp_ordered('>=', llvm_v, ir.Constant(llvm_v.type, 0.0))
            return self.select(pos, llvm_v, neg_v, name=name)
        raise NotImplementedError()

    def add(self, llvm_v1, llvm_v2, name=''):
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().add(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fadd(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def sub(self, llvm_v1, llvm_v2, name=''):
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().sub(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fsub(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def mul(self, llvm_v1, llvm_v2, name=''):
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().mul(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fmul(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def div(self, llvm_v1, llvm_v2, name=''):
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return self.sdiv(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fdiv(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def floordiv(self, llvm_v1, llvm_v2, name=''):
        ty = llvm_v1.type
        if llvm_is_int(ty):
            q = self.sdiv(llvm_v1, llvm_v2, name=name + '.sdiv')
            r = self.srem(llvm_v1, llvm_v2, name=name + '.srem')
            zero = ir.Constant(ty, 0)
            one = ir.Constant(ty, 1)
            r_nz = self.icmp_signed('!=', r, zero)
            diff_sign = self.icmp_signed('<', self.xor(r, llvm_v2), zero)
            adjust = self.and_(r_nz, diff_sign)
            return self.select(adjust, self.sub(q, one), q, name=name)
        if llvm_is_number(ty):
            q = self.fdiv(llvm_v1, llvm_v2, name=name + '.fdiv')
            floor_intr = llvm_intrinsic('llvm.floor', ty)
            return self.call(floor_intr, (q,), name=name)
        raise NotImplementedError()

    def mod(self, llvm_v1, llvm_v2, name=''):
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return self.srem(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.frem(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def divmod(self, llvm_v1, llvm_v2, name=''):
        ty = llvm_v1.type
        if llvm_is_number(ty):
            q = self.floordiv(llvm_v1, llvm_v2, name + '.quot')
            r = self.sub(llvm_v1, self.mul(q, llvm_v2), name + '.rem')
            struct_ty = Type.struct([ty, ty])
            agg = ir.Constant(struct_ty, ir.Undefined)
            agg = self.insert_value(agg, q, 0)
            return self.insert_value(agg, r, 1, name=name)
        raise NotImplementedError()

    def cmp(self, op, llvm_v1, llvm_v2, name=''):
        cmpop = {
            'eq': '==',
            'ge': '>=',
            'gt': '>',
            'le': '<=',
            'lt': '<',
            'ne': '!=',
        }[op]
        if llvm_is_int(llvm_v1.type):
            return self.icmp_signed(cmpop, llvm_v1, llvm_v2, name=name)
        if llvm_is_number(llvm_v1.type):
            return self.fcmp_ordered(cmpop, llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def pow(self, llvm_v1, llvm_v2, name=''):
        pow_intr = llvm_intrinsic('llvm.pow', llvm_v1.type)
        return self.call(pow_intr, (llvm_v1, llvm_v2), name=name)


class llvm_compiled_fun:
    def __init__(self, llvm_fun, arg_t, return_t):
        self.llvm_fun = llvm_fun
        self.arg_t = list(arg_t)
        self.return_t = return_t
        self._fn = llvm_compiled_funptr(llvm_fun)

    def __call__(self, **args):
        ordered_args = [args[v] for (_, v) in self.arg_t]
        return self._fn(*ordered_args)


class llvm_compiled_ordered_fun:
    def __init__(self, llvm_fun, arg_t, return_t):
        self.llvm_fun = llvm_fun
        self.arg_t = list(arg_t)
        self.return_t = return_t
        self._fn = llvm_compiled_funptr(llvm_fun)

    def __call__(self, *args):
        return self._fn(*args)


def _make_struct_trampoline(llvm_fun):
    fn_ty = llvm_type_fun(llvm_fun.type)
    ret_ty = fn_ty.return_type
    tramp_ty = Type.function(Type.void(), list(fn_ty.args) + [Type.pointer(ret_ty)])
    tramp_name = __llvm_module.get_unique_name(llvm_fun.name + '__sret')
    tramp = llvm_add_function(tramp_ty, tramp_name)
    bb = tramp.append_basic_block('entry')
    b = ir.IRBuilder(bb)
    res = b.call(llvm_fun, list(tramp.args[:-1]))
    b.store(res, tramp.args[-1])
    b.ret_void()
    return tramp


def llvm_compiled_funptr(llvm_fun):
    fn_ty = llvm_type_fun(llvm_fun.type)
    if isinstance(fn_ty.return_type, ir.LiteralStructType):
        tramp = _make_struct_trampoline(llvm_fun)
        addr = _jit_compile_function(tramp)
        struct_cls = ctypes_type(fn_ty.return_type)
        cproto = ctypes.CFUNCTYPE(
            None,
            *(ctypes_type(t) for t in fn_ty.args),
            ctypes.POINTER(struct_cls),
        )
        cfunc = cproto(addr)
        arg_types = tuple(fn_ty.args)
        ret_type = fn_ty.return_type

        def wrapper(*args):
            cargs = [_to_ctypes_arg(t, a) for t, a in zip(arg_types, args)]
            out = struct_cls()
            cfunc(*cargs, ctypes.byref(out))
            return _from_ctypes_result(ret_type, out)

        return wrapper

    addr = _jit_compile_function(llvm_fun)
    return llvm_funptr(fn_ty, addr)

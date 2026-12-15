import re
from pathlib import Path

import pytest

import py_llvm_compile

REPO_ROOT = Path(__file__).resolve().parent.parent
DOC_FILES = [
    REPO_ROOT / "README.md",
    *sorted((REPO_ROOT / "docs").glob("*.md")),
]
_PYTHON_BLOCK_RE = re.compile(r"```python\n(.*?)```", re.DOTALL)


def _collect_markdown_python_blocks() -> list[tuple[str, str]]:
    cases: list[tuple[str, str]] = []
    for doc_path in DOC_FILES:
        rel = doc_path.relative_to(REPO_ROOT)
        text = doc_path.read_text(encoding="utf-8")
        for idx, match in enumerate(_PYTHON_BLOCK_RE.finditer(text), start=1):
            cases.append((f"{rel}#block{idx}", match.group(1)))
    return cases


@pytest.mark.parametrize("block_id,code", _collect_markdown_python_blocks())
def test_markdown_python_examples_execute(block_id: str, code: str) -> None:
    namespace: dict[str, object] = {"__name__": "__doc_example__"}
    exec(compile(code, block_id, "exec"), namespace)


def test_api_reference_and_docstrings_cover_all_public_exports() -> None:
    api_ref_text = (REPO_ROOT / "docs" / "api_reference.md").read_text(encoding="utf-8")
    missing_in_ref = [sym for sym in py_llvm_compile.__all__ if sym not in api_ref_text]
    assert not missing_in_ref, f"Undocumented exports in api_reference.md: {missing_in_ref}"

    for sym in py_llvm_compile.__all__:
        obj = getattr(py_llvm_compile, sym)
        if callable(obj) and not isinstance(obj, py_llvm_compile.ASTType):
            assert obj.__doc__, f"Public callable/class {sym!r} is missing a docstring"

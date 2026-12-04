import SciLeanSlopManual

open Verso.Genre.Manual
open Verso.Output Html
open Lean (Html)

/-- Shown on every page: the manual is AI-written (Tomáš, 2026-12-04). -/
def aiWarning : Html := html%{
  <div class="ai-warning" role="note">
    <strong>Warning: this manual is purely AI-generated.</strong>
    No human wrote or reviewed its text. The code examples are checked by Lean when the manual is built; the explanations are not.
  </div>
}

def aiWarningStyle : Html := html%{
  <style>{Html.raw ".ai-warning { background: #fff3cd; border: 2px solid #d39e00; border-radius: 4px; color: #533f03; padding: 0.6em 1em; margin: 0.5em 0 1em 0; font-size: 0.95em; }"}</style>
}

/-- `extraContents` is placed after the page's contents; move the warning to the top. -/
def aiWarningScript : Html := html%{
  <script>{Html.raw "document.addEventListener('DOMContentLoaded', () => { const w = document.querySelector('.ai-warning'); const c = document.querySelector('main .content-wrapper'); if (w && c) c.prepend(w); });"}</script>
}

def main (args : List String) : IO UInt32 :=
  manualMain (%doc SciLeanSlopManual) (options := args)
    (config := { emitTeX := false, emitHtmlSingle := .no,
                 extraHead := #[aiWarningStyle, aiWarningScript], extraContents := #[aiWarning] })

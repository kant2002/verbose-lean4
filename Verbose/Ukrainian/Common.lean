import Verbose.Tactics.Common

open Lean

namespace Verbose.Ukrainian

declare_syntax_cat appliedToUK
syntax "appliqué à " sepBy(term, " et ") : appliedToUK

def appliedToUKTerm : TSyntax `appliedToUK → Array Term
| `(appliedToUK| appliqué à $[$args]et*) => args
| _ => default -- This will never happen as long as nobody extends appliedTo

declare_syntax_cat usingStuffUK
syntax " en utilisant " sepBy(term, " et ") : usingStuffUK
syntax " en utilisant que " term : usingStuffUK

def usingStuffUKToTerm : TSyntax `usingStuffUK → Array Term
| `(usingStuffUK| en utilisant $[$args]et*) => args
| `(usingStuffUK| en utilisant que $x) => #[Unhygienic.run `(strongAssumption% $x)]
| _ => default -- This will never happen as long as nobody extends appliedTo

declare_syntax_cat maybeAppliedUK
syntax term (appliedToUK)? (usingStuffUK)? : maybeAppliedUK

def maybeAppliedUKToTerm : TSyntax `maybeAppliedUK → MetaM Term
| `(maybeAppliedUK| $e:term) => pure e
| `(maybeAppliedUK| $e:term $args:appliedToUK) => `($e $(appliedToUKTerm args)*)
| `(maybeAppliedUK| $e:term $args:usingStuffUK) => `($e $(usingStuffUKToTerm args)*)
| `(maybeAppliedUK| $e:term $args:appliedToUK $extras:usingStuffUK) =>
  `($e $(appliedToUKTerm args)* $(usingStuffUKToTerm extras)*)
| _ => pure ⟨Syntax.missing⟩ -- This should never happen

/-- Build a maybe applied syntax ukom a list of term.
When the list has at least two elements, the first one is a function
and the second one is its main arguments. When there is a third element, it is assumed
to be the type of a prop argument. -/
def listTermToMaybeApplied : List Term → MetaM (TSyntax `maybeAppliedUK)
| [x] => `(maybeAppliedUK|$x:term)
| [x, y] => `(maybeAppliedUK|$x:term appliqué à $y)
| [x, y, z] => `(maybeAppliedUK|$x:term appliqué à $y en utilisant que $z)
| x::y::l => `(maybeAppliedUK|$x:term appliqué à $y:term en utilisant que [$(.ofElems l.toArray),*])
| _ => pure ⟨Syntax.missing⟩ -- This should never happen

declare_syntax_cat newStuffUK
syntax (ppSpace colGt maybeTypedIdent)* : newStuffUK
syntax maybeTypedIdent "tel que" ppSpace colGt maybeTypedIdent : newStuffUK
syntax maybeTypedIdent "tel que" ppSpace colGt maybeTypedIdent " et " ppSpace colGt maybeTypedIdent : newStuffUK

def newStuffUKToArray : TSyntax `newStuffUK → Array MaybeTypedIdent
| `(newStuffUK| $news:maybeTypedIdent*) => Array.map toMaybeTypedIdent news
| `(newStuffUK| $x:maybeTypedIdent tel que $news:maybeTypedIdent) =>
    Array.map toMaybeTypedIdent #[x, news]
| `(newStuffUK| $x:maybeTypedIdent tel que $y:maybeTypedIdent et $z) =>
    Array.map toMaybeTypedIdent #[x, y, z]
| _ => #[]

def listMaybeTypedIdentToNewStuffSuchThatUK : List MaybeTypedIdent → MetaM (TSyntax `newStuffUK)
| [x] => do `(newStuffUK| $(← x.stx):maybeTypedIdent)
| [x, y] => do `(newStuffUK| $(← x.stx):maybeTypedIdent tel que $(← y.stx'))
| [x, y, z] => do `(newStuffUK| $(← x.stx):maybeTypedIdent tel que $(← y.stx) et $(← z.stx))
| _ => pure default

declare_syntax_cat newFactsUK
syntax colGt namedType : newFactsUK
syntax colGt namedType " et "  colGt namedType : newFactsUK
syntax colGt namedType ", "  colGt namedType " et "  colGt namedType : newFactsUK

def newFactsUKToArray : TSyntax `newFactsUK → Array NamedType
| `(newFactsUK| $x:namedType) => #[toNamedType x]
| `(newFactsUK| $x:namedType et $y:namedType) =>
    #[toNamedType x, toNamedType y]
| `(newFactsUK| $x:namedType, $y:namedType et $z:namedType) =>
    #[toNamedType x, toNamedType y, toNamedType z]
| _ => #[]

def newFactsUKToTypeTerm : TSyntax `newFactsUK → MetaM Term
| `(newFactsUK| $x:namedType) => do
    namedTypeToTypeTerm x
| `(newFactsUK| $x:namedType et $y) => do
    let xT ← namedTypeToTypeTerm x
    let yT ← namedTypeToTypeTerm y
    `($xT ∧ $yT)
| `(newFactsUK| $x:namedType, $y:namedType et $z) => do
    let xT ← namedTypeToTypeTerm x
    let yT ← namedTypeToTypeTerm y
    let zT ← namedTypeToTypeTerm z
    `($xT ∧ $yT ∧ $zT)
| _ => throwError "N'a pas pu convertir la description des nouveaux faits en un terme."

open Tactic Lean.Elab.Tactic.RCases in
def newFactsUKToRCasesPatt : TSyntax `newFactsUK → RCasesPatt
| `(newFactsUK| $x:namedType) => namedTypeListToRCasesPatt [x]
| `(newFactsUK| $x:namedType et $y:namedType) => namedTypeListToRCasesPatt [x, y]
| `(newFactsUK|  $x:namedType, $y:namedType et $z:namedType) => namedTypeListToRCasesPatt [x, y, z]
| _ => default

def listMaybeTypedIdentToNewFactsUK : List MaybeTypedIdent → MetaM (TSyntax `newFactsUK)
| [x] => do `(newFactsUK| $(.mk (← x.stx)))
| [x, y] => do `(newFactsUK| $(.mk (← x.stx).raw):namedType et $(.mk (← y.stx)))
| [x, y, z] => do `(newFactsUK| $(.mk (← x.stx)):namedType, $(.mk (← y.stx)) et $(.mk (← z.stx)))
| _ => pure default

syntax telsQue := "tel que " <|> "tels que "

declare_syntax_cat newObjectUK
syntax maybeTypedIdent "tel que " maybeTypedIdent : newObjectUK
syntax maybeTypedIdent "tel que " maybeTypedIdent colGt " et " maybeTypedIdent : newObjectUK
syntax maybeTypedIdent "tel que " maybeTypedIdent ", " colGt maybeTypedIdent colGt " et " maybeTypedIdent : newObjectUK

syntax maybeTypedIdent " et " maybeTypedIdent telsQue maybeTypedIdent : newObjectUK
syntax maybeTypedIdent " et " maybeTypedIdent telsQue maybeTypedIdent colGt " et " maybeTypedIdent : newObjectUK
syntax maybeTypedIdent " et " maybeTypedIdent telsQue maybeTypedIdent ", " colGt maybeTypedIdent colGt " et " maybeTypedIdent : newObjectUK

def newObjectUKToTerm : TSyntax `newObjectUK → MetaM Term
| `(newObjectUK| $x:maybeTypedIdent tel que $new) => do
    let x' ← maybeTypedIdentToExplicitBinder x
    -- TODO Better error handling
    let newT := (toMaybeTypedIdent new).2.get!
    `(∃ $(.mk x'), $newT)
| `(newObjectUK| $x:maybeTypedIdent tel que $new₁ et $new₂) => do
    let x' ← maybeTypedIdentToExplicitBinder x
    let new₁T := (toMaybeTypedIdent new₁).2.get!
    let new₂T := (toMaybeTypedIdent new₂).2.get!
    `(∃ $(.mk x'), $new₁T ∧ $new₂T)
| `(newObjectUK| $x:maybeTypedIdent tel que $new₁, $new₂ et $new₃) => do
    let x' ← maybeTypedIdentToExplicitBinder x
    let new₁T := (toMaybeTypedIdent new₁).2.get!
    let new₂T := (toMaybeTypedIdent new₂).2.get!
    let new₃T := (toMaybeTypedIdent new₃).2.get!
    `(∃ $(.mk x'), $new₁T ∧ $new₂T ∧ $new₃T)
| `(newObjectUK| $x:maybeTypedIdent et $y:maybeTypedIdent $_:telsQue $new) => do
    let x' ← maybeTypedIdentToExplicitBinder x
    let y' ← maybeTypedIdentToExplicitBinder y
    -- TODO Better error handling
    let newT := (toMaybeTypedIdent new).2.get!
    `(∃ $(.mk x'), ∃ $(.mk y'), $newT)
| `(newObjectUK| $x:maybeTypedIdent et $y:maybeTypedIdent tel que $new₁ et $new₂) => do
    let x' ← maybeTypedIdentToExplicitBinder x
    let y' ← maybeTypedIdentToExplicitBinder y
    let new₁T := (toMaybeTypedIdent new₁).2.get!
    let new₂T := (toMaybeTypedIdent new₂).2.get!
    `(∃ $(.mk x'), ∃ $(.mk y'), $new₁T ∧ $new₂T)
| `(newObjectUK| $x:maybeTypedIdent et $y:maybeTypedIdent tel que $new₁, $new₂ et $new₃) => do
    let x' ← maybeTypedIdentToExplicitBinder x
    let y' ← maybeTypedIdentToExplicitBinder y
    let new₁T := (toMaybeTypedIdent new₁).2.get!
    let new₂T := (toMaybeTypedIdent new₂).2.get!
    let new₃T := (toMaybeTypedIdent new₃).2.get!
    `(∃ $(.mk x'), ∃ $(.mk y'), $new₁T ∧ $new₂T ∧ $new₃T)
| _ => throwError "N'a pas pu convertir la description du nouvel object en un terme."

def newObjectUKToMaybeTypedIdentList : TSyntax `newObjectUK → List (TSyntax `maybeTypedIdent)
| `(newObjectUK| $x:maybeTypedIdent tel que $new) => [x, new]
| `(newObjectUK| $x:maybeTypedIdent tel que $new₁ et $new₂) => [x, new₁, new₂]
| `(newObjectUK| $x:maybeTypedIdent tel que $new₁, $new₂ et $new₃) => [x, new₁, new₂, new₃]
| `(newObjectUK| $x:maybeTypedIdent et $y:maybeTypedIdent $_ $new) => [x, y, new]
| `(newObjectUK| $x:maybeTypedIdent et $y:maybeTypedIdent $_ $new₁ et $new₂) => [x, y, new₁, new₂]
| `(newObjectUK| $x:maybeTypedIdent et $y:maybeTypedIdent $_ $new₁, $new₂ et $new₃) => [x, y, new₁, new₂, new₃]
| _ => []


def newObjectUKToArray : TSyntax `newObjectUK → Array MaybeTypedIdent
| `(newObjectUK| $x:maybeTypedIdent tel que $news:maybeTypedIdent) =>
    Array.map toMaybeTypedIdent #[x, news]
| `(newObjectUK| $x:maybeTypedIdent tel que $y:maybeTypedIdent et $z) =>
    Array.map toMaybeTypedIdent #[x, y, z]
| _ => #[]

open Tactic Lean.Elab.Tactic.RCases in
def newObjectUKToRCasesPatt (newObj : TSyntax `newObjectUK) : RCasesPatt :=
  maybeTypedIdentListToRCasesPatt <| newObjectUKToMaybeTypedIdentList newObj

-- FIXME: the code below is ugly, written in a big hurry.
def listMaybeTypedIdentToNewObjectUK : List MaybeTypedIdent → MetaM (TSyntax `newObjectUK)
| [x, y] => do `(newObjectUK| $(← x.stx):maybeTypedIdent tel que $(← y.stx'))
| [x, y, z] => do `(newObjectUK| $(← x.stx):maybeTypedIdent tel que $(← y.stx) et $(← z.stx))
| _ => pure default

declare_syntax_cat factsUK
syntax term : factsUK
syntax term " et " term : factsUK
syntax term ", " term " et " term : factsUK
syntax term ", " term ", " term " et " term : factsUK

def factsUKToArray : TSyntax `factsUK → Array Term
| `(factsUK| $x:term) => #[x]
| `(factsUK| $x:term et $y:term) => #[x, y]
| `(factsUK| $x:term, $y:term et $z:term) => #[x, y, z]
| `(factsUK| $x:term, $y:term, $z:term et $w:term) => #[x, y, z, w]
| _ => #[]

def arrayToFactsUK : Array Term → CoreM (TSyntax `factsUK)
| #[x] => `(factsUK| $x:term)
| #[x, y] => `(factsUK| $x:term et $y:term)
| #[x, y, z] => `(factsUK| $x:term, $y:term et $z:term)
| #[x, y, z, w] => `(factsUK| $x:term, $y:term, $z:term et $w:term)
| _ => default

def factsUKToTypeTerm : TSyntax `factsUK → MetaM Term
| `(factsUK| $x:term) => `($x)
| `(factsUK| $x:term et $y) => `($x ∧ $y)
| `(factsUK| $x:term, $y:term et $z) => `($x ∧ $y ∧ $z)
| _ => throwError "N'a pas pu convertir la description des nouveaux faits en un terme."

/-- Convert an expression to a `maybeAppliedUK` syntax object, in `MetaM`. -/
def _root_.Lean.Expr.toMaybeAppliedUK (e : Expr) : MetaM (TSyntax `maybeAppliedUK) := do
  let fn := e.getAppFn
  let fnS ← PrettyPrinter.delab fn
  match e.getAppArgs.toList with
  | [] => `(maybeAppliedUK|$fnS:term)
  | [x] => do
      let xS ← PrettyPrinter.delab x
      `(maybeAppliedUK|$fnS:term appliqué à $xS:term)
  | s => do
      let mut arr : Syntax.TSepArray `term "," := ∅
      for x in s do
        arr := arr.push (← PrettyPrinter.delab x)
      `(maybeAppliedUK|$fnS:term appliqué à [$arr:term,*])

declare_syntax_cat newObjectNameLessUK
syntax maybeTypedIdent "tel que " term : newObjectNameLessUK
syntax maybeTypedIdent "tel que " term colGt " et " term : newObjectNameLessUK
syntax maybeTypedIdent "tel que " term ", " colGt term colGt " et " term : newObjectNameLessUK

syntax maybeTypedIdent " et " maybeTypedIdent telsQue term : newObjectNameLessUK
syntax maybeTypedIdent " et " maybeTypedIdent telsQue term colGt " et " term : newObjectNameLessUK
syntax maybeTypedIdent " et " maybeTypedIdent telsQue term ", " colGt term colGt " et " term : newObjectNameLessUK

def newObjectNameLessUKToLists : TSyntax `newObjectNameLessUK → (List (TSyntax `maybeTypedIdent) × List Term)
| `(newObjectNameLessUK| $x:maybeTypedIdent tel que $new) =>
  ([x], [new])
| `(newObjectNameLessUK| $x:maybeTypedIdent tel que $new₁ et $new₂) =>
  ([x], [new₁, new₂])
| `(newObjectNameLessUK| $x:maybeTypedIdent tel que $new₁, $new₂ et $new₃) =>
  ([x], [new₁, new₂, new₃])
| `(newObjectNameLessUK| $x:maybeTypedIdent et $y:maybeTypedIdent $_ $new) =>
  ([x, y], [new])
| `(newObjectNameLessUK| $x:maybeTypedIdent et $y:maybeTypedIdent $_ $new₁ et $new₂) =>
  ([x, y], [new₁, new₂])
| `(newObjectNameLessUK| $x:maybeTypedIdent et $y:maybeTypedIdent $_ $new₁, $new₂ et $new₃) =>
  ([x, y], [new₁, new₂, new₃])
| _ => default

def newObjectNameLessUKToTerm (no : TSyntax `newObjectNameLessUK) : MetaM Term :=
  let (xs, news) := newObjectNameLessUKToLists no
  newObjNlToTerm xs news

def newObjectNameLessUKToArray (no : TSyntax `newObjectNameLessUK) : Array MaybeTypedIdent :=
  let (xs, news) := newObjectNameLessUKToLists no
  newObjNlToArray xs news

open Tactic Lean.Elab.Tactic.RCases in
def newObjectNameLessUKToRCasesPatt (no : TSyntax `newObjectNameLessUK) : RCasesPatt :=
  let (xs, news) := newObjectNameLessUKToLists no
  newObjNlToRCasesPatt xs news

def listMaybeTypedIdentToNewObjectNameLessUK : List MaybeTypedIdent → MetaM (TSyntax `newObjectNameLessUK)
| [(x, some t), (_, some s)] => do `(newObjectNameLessUK| ($(mkIdent x):ident : $t) tel que $s)
| [(x, none), (_, some s)] => do `(newObjectNameLessUK| $(mkIdent x):ident tel que $s)
| [(x, none), (_, some s), (_, some r)] => do `(newObjectNameLessUK| $(mkIdent x):ident tel que $s et $r)
| [(x, some t), (_, some s), (_, some r)] => do `(newObjectNameLessUK| ($(mkIdent x):ident : $t) tel que $s et $r)
| _ => pure default

implement_endpoint (lang := uk) nameAlreadyUsed (n : Name) : CoreM String :=
pure s!"Le nom {n} est déjà utilisé."

implement_endpoint (lang := uk) notDefEq (e val : MessageData) : CoreM MessageData :=
pure m!"L’expression fournie{e}\nn’est pas égale par définition à celle attendue{val}"

implement_endpoint (lang := uk) notAppConst : CoreM String :=
pure "Ceci n’est pas l’application d’une définition."

implement_endpoint (lang := uk) cannotExpand : CoreM String :=
pure "Impossible de déplier la définition du symbole de tête."

implement_endpoint (lang := uk) doesntFollow (tgt : MessageData) : CoreM MessageData :=
pure m!"L’affirmation {tgt} ne semble pas découler directement d’au plus une hypothèse locale."

implement_endpoint (lang := uk) couldNotProve (goal : Format) : CoreM String :=
pure s!"La justification a échoué :\n{goal}"

implement_endpoint (lang := uk) failedProofUsing (goal : Format) : CoreM String :=
pure s!"La justification en utilisant les faits fournis a échoué :\n{goal}"

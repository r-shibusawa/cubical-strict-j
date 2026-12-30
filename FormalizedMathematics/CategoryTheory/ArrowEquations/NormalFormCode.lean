/-!
# The code of a long normal form determines the term

Terms of the simply typed lambda calculus with constants are written with levels: in a context
of length `m` the variables are the numbers below `m`, and an abstraction binds the variable
`m`. Neutral terms and long normal forms are defined by one typing relation `J` with a mode
(`false` for neutral, `true` for long normal form).

The code of a term forgets the types at the abstractions. The theorem `code_injective` says
that two neutral terms in the same context with the same code are equal and have the same
type, and that two long normal forms of the same type in the same context with the same code
are equal.
-/

namespace ArrowEquations.NormalFormCode

/-- Types without products: atoms and function types. -/
inductive Ty where
  | atom : Nat → Ty
  | arr : Ty → Ty → Ty

/-- Terms with variables named by levels, constants, application and typed abstraction. -/
inductive Tm where
  | var : Nat → Tm
  | cst : Nat → Tm
  | app : Tm → Tm → Tm
  | lam : Ty → Tm → Tm

/-- Codes: terms without the types at the abstractions. -/
inductive Code where
  | var : Nat → Code
  | cst : Nat → Code
  | app : Code → Code → Code
  | lam : Code → Code

/-- The code of a term. -/
def code : Tm → Code
  | .var n => .var n
  | .cst i => .cst i
  | .app s t => .app (code s) (code t)
  | .lam _ t => .lam (code t)

/-- The type of the variable with a given level in a context. -/
def lookup : List Ty → Nat → Option Ty
  | [], _ => none
  | A :: _, 0 => some A
  | _ :: Γ, n + 1 => lookup Γ n

/-- `J sig false Γ s A`: `s` is a neutral term of type `A` in the context `Γ`.
`J sig true Γ t A`: `t` is a long normal form of type `A` in `Γ`.
The constant `i` has the type `sig i`. -/
inductive J (sig : Nat → Ty) : Bool → List Ty → Tm → Ty → Prop where
  | var {Γ n A} : lookup Γ n = some A → J sig false Γ (.var n) A
  | cst {Γ i} : J sig false Γ (.cst i) (sig i)
  | app {Γ s t A B} : J sig false Γ s (.arr B A) → J sig true Γ t B → J sig false Γ (.app s t) A
  | neu {Γ s p} : J sig false Γ s (.atom p) → J sig true Γ s (.atom p)
  | lam {Γ t A B} : J sig true (Γ ++ [A]) t B → J sig true Γ (.lam A t) (.arr A B)

/-- Terms with the same code are equal, and have the same type, if they are neutral or if
their types are assumed to be equal. -/
theorem code_injective_aux {sig : Nat → Ty} {b : Bool} {Γ : List Ty} {t : Tm} {A : Ty}
    (h : J sig b Γ t A) :
    ∀ {t' : Tm} {A' : Ty}, J sig b Γ t' A' → code t = code t' → (b = false ∨ A = A') →
      t = t' ∧ A = A' := by
  induction h with
  | var hl =>
    intro t' A' h' hc _
    cases h' with
    | var hl' =>
      injection hc with hn
      subst hn
      have e := hl.symm.trans hl'
      injection e with e
      exact ⟨rfl, e⟩
    | cst => injection hc
    | app _ _ => injection hc
  | cst =>
    intro t' A' h' hc _
    cases h' with
    | var _ => injection hc
    | cst =>
      injection hc with hi
      subst hi
      exact ⟨rfl, rfl⟩
    | app _ _ => injection hc
  | app _ _ ihs iht =>
    intro t' A' h' hc _
    cases h' with
    | var _ => injection hc
    | cst => injection hc
    | app hs' ht' =>
      injection hc with hc1 hc2
      have e1 := ihs hs' hc1 (Or.inl rfl)
      have es := e1.1
      have ety := e1.2
      injection ety with eB eA
      subst es
      subst eB
      subst eA
      have e2 := iht ht' hc2 (Or.inr rfl)
      have et := e2.1
      subst et
      exact ⟨rfl, rfl⟩
  | neu _ ih =>
    intro t' A' h' hc hor
    cases h' with
    | neu hs' =>
      have e := ih hs' hc (Or.inl rfl)
      exact e
    | lam _ =>
      cases hor with
      | inl hb => injection hb
      | inr hA => injection hA
  | lam _ ih =>
    intro t' A' h' hc hor
    cases h' with
    | neu _ =>
      cases hor with
      | inl hb => injection hb
      | inr hA => injection hA
    | lam ht' =>
      cases hor with
      | inl hb => injection hb
      | inr hA =>
        injection hA with eA eB
        subst eA
        subst eB
        injection hc with hc1
        have e := ih ht' hc1 (Or.inr rfl)
        have et := e.1
        subst et
        exact ⟨rfl, rfl⟩

/-- Two neutral terms in the same context with the same code are equal and have the same
type. -/
theorem code_injective_neutral {sig : Nat → Ty} {Γ : List Ty} {s s' : Tm} {A A' : Ty}
    (h : J sig false Γ s A) (h' : J sig false Γ s' A') (hc : code s = code s') :
    s = s' ∧ A = A' :=
  code_injective_aux h h' hc (Or.inl rfl)

/-- Two long normal forms of the same type in the same context with the same code are
equal. -/
theorem code_injective {sig : Nat → Ty} {Γ : List Ty} {t t' : Tm} {A : Ty}
    (h : J sig true Γ t A) (h' : J sig true Γ t' A) (hc : code t = code t') : t = t' :=
  (code_injective_aux h h' hc (Or.inr rfl)).1

end ArrowEquations.NormalFormCode

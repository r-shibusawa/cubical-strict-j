/-!
# Types with products are products of pure types

Types are built from atoms and a unit type by products and function types. A type is *pure* if
the unit type and products do not occur in it. The function `nf` sends a type to a type which
is built from pure types and the unit type by products (`nf_prodPure`).

In the interpretation of the types in sets (`Sem`), with an arbitrary set for every atom, there
are maps `nfTo` and `nfFrom` between a type and its normal form. They are inverse to each other
up to the extensional equality `R` of the type, which is equality at the atoms and is extended
to products componentwise and to function types by "related arguments give related values"
(`nf_iso`). The relation `R` is symmetric and transitive; it is used so that the extensionality
of functions is not needed as an axiom.
-/

namespace ArrowEquations

/-- Types: atoms, the unit type, products and function types. -/
inductive Ty where
  | atom : Nat → Ty
  | top : Ty
  | prod : Ty → Ty → Ty
  | arr : Ty → Ty → Ty

/-- `cur N P` is the type of the functions from `N` to `P`, with the products in `N` curried
and the unit type in `N` removed. -/
def cur : Ty → Ty → Ty
  | .top, P => P
  | .prod N1 N2, P => cur N1 (cur N2 P)
  | .atom n, P => .arr (.atom n) P
  | .arr A B, P => .arr (.arr A B) P

/-- `dist N M` is the type of the functions from `N` to `M`, distributed over the products
in `M`. -/
def dist (N : Ty) : Ty → Ty
  | .top => .top
  | .prod M1 M2 => .prod (dist N M1) (dist N M2)
  | .atom n => cur N (.atom n)
  | .arr A B => cur N (.arr A B)

/-- The normal form of a type. -/
def nf : Ty → Ty
  | .atom n => .atom n
  | .top => .top
  | .prod A B => .prod (nf A) (nf B)
  | .arr A B => dist (nf A) (nf B)

/-- Pure types: no unit type and no products. -/
def pure : Ty → Prop
  | .atom _ => True
  | .top => False
  | .prod _ _ => False
  | .arr A B => pure A ∧ pure B

/-- Types built from pure types and the unit type by products. -/
def prodPure : Ty → Prop
  | .atom _ => True
  | .top => True
  | .prod A B => prodPure A ∧ prodPure B
  | .arr A B => pure A ∧ pure B

theorem pure_prodPure : ∀ A, pure A → prodPure A
  | .atom _, _ => trivial
  | .top, h => h.elim
  | .prod _ _, h => h.elim
  | .arr _ _, h => h

theorem cur_pure : ∀ N P, prodPure N → pure P → pure (cur N P)
  | .top, _, _, hP => hP
  | .prod N1 N2, P, h, hP => cur_pure N1 (cur N2 P) h.1 (cur_pure N2 P h.2 hP)
  | .atom _, _, _, hP => ⟨trivial, hP⟩
  | .arr _ _, _, h, hP => ⟨h, hP⟩

theorem dist_prodPure (N : Ty) (hN : prodPure N) : ∀ M, prodPure M → prodPure (dist N M)
  | .top, _ => trivial
  | .prod M1 M2, h => ⟨dist_prodPure N hN M1 h.1, dist_prodPure N hN M2 h.2⟩
  | .atom n, _ => pure_prodPure _ (cur_pure N (.atom n) hN trivial)
  | .arr A B, h => pure_prodPure _ (cur_pure N (.arr A B) hN h)

/-- The normal form is built from pure types and the unit type by products. -/
theorem nf_prodPure : ∀ A, prodPure (nf A)
  | .atom _ => trivial
  | .top => trivial
  | .prod A B => ⟨nf_prodPure A, nf_prodPure B⟩
  | .arr A B => dist_prodPure (nf A) (nf_prodPure A) (nf B) (nf_prodPure B)

/-- The interpretation of the types in sets. -/
def Sem (ρ : Nat → Type) : Ty → Type
  | .atom n => ρ n
  | .top => Unit
  | .prod A B => Sem ρ A × Sem ρ B
  | .arr A B => Sem ρ A → Sem ρ B

/-- Extensional equality. -/
def R (ρ : Nat → Type) : (A : Ty) → Sem ρ A → Sem ρ A → Prop
  | .atom _, x, y => x = y
  | .top, _, _ => True
  | .prod A B, x, y => R ρ A x.1 y.1 ∧ R ρ B x.2 y.2
  | .arr A B, f, g => ∀ x y, R ρ A x y → R ρ B (f x) (g y)

variable {ρ : Nat → Type}

theorem R_sym : ∀ A (x y : Sem ρ A), R ρ A x y → R ρ A y x
  | .atom _, _, _, h => Eq.symm h
  | .top, _, _, _ => trivial
  | .prod A B, _, _, h => ⟨R_sym A _ _ h.1, R_sym B _ _ h.2⟩
  | .arr A B, _, _, h => fun x y hxy => R_sym B _ _ (h y x (R_sym A _ _ hxy))

theorem R_trans : ∀ A (x y z : Sem ρ A), R ρ A x y → R ρ A y z → R ρ A x z
  | .atom _, _, _, _, h1, h2 => Eq.trans h1 h2
  | .top, _, _, _, _, _ => trivial
  | .prod A B, _, _, _, h1, h2 => ⟨R_trans A _ _ _ h1.1 h2.1, R_trans B _ _ _ h1.2 h2.2⟩
  | .arr A B, _, _, _, h1, h2 => fun x z hxz =>
      R_trans B _ _ _ (h1 x z hxz) (h2 z z (R_trans A _ _ _ (R_sym A _ _ hxz) hxz))

/-- An element related to something is related to itself. -/
theorem R_left (A : Ty) (x y : Sem ρ A) (h : R ρ A x y) : R ρ A x x :=
  R_trans A _ _ _ h (R_sym A _ _ h)

theorem R_right (A : Ty) (x y : Sem ρ A) (h : R ρ A x y) : R ρ A y y :=
  R_trans A _ _ _ (R_sym A _ _ h) h

/-- Related functions from `N` to `P`. -/
def RF (ρ : Nat → Type) (N P : Ty) (f g : Sem ρ N → Sem ρ P) : Prop :=
  ∀ x y, R ρ N x y → R ρ P (f x) (g y)

def curTo : (N P : Ty) → (Sem ρ N → Sem ρ P) → Sem ρ (cur N P)
  | .top, _, f => f ()
  | .prod N1 N2, P, f => curTo N1 (cur N2 P) (fun x1 => curTo N2 P (fun x2 => f (x1, x2)))
  | .atom _, _, f => f
  | .arr _ _, _, f => f

def curFrom : (N P : Ty) → Sem ρ (cur N P) → Sem ρ N → Sem ρ P
  | .top, _, g, _ => g
  | .prod N1 N2, P, g, x => curFrom N2 P (curFrom N1 (cur N2 P) g x.1) x.2
  | .atom _, _, g, x => g x
  | .arr _ _, _, g, x => g x

theorem curTo_R : ∀ N P (f f' : Sem ρ N → Sem ρ P), RF ρ N P f f' →
    R ρ (cur N P) (curTo N P f) (curTo N P f')
  | .top, _, _, _, h => h () () trivial
  | .prod N1 N2, P, _, _, h =>
      curTo_R N1 (cur N2 P) _ _ (fun x1 y1 h1 =>
        curTo_R N2 P _ _ (fun x2 y2 h2 => h (x1, x2) (y1, y2) ⟨h1, h2⟩))
  | .atom _, _, _, _, h => h
  | .arr _ _, _, _, _, h => h

theorem curFrom_R : ∀ N P (g g' : Sem ρ (cur N P)), R ρ (cur N P) g g' →
    RF ρ N P (curFrom N P g) (curFrom N P g')
  | .top, _, _, _, h => fun _ _ _ => h
  | .prod N1 N2, P, g, g', h => fun x y hxy =>
      curFrom_R N2 P _ _ (curFrom_R N1 (cur N2 P) g g' h x.1 y.1 hxy.1) x.2 y.2 hxy.2
  | .atom _, _, _, _, h => h
  | .arr _ _, _, _, _, h => h

theorem cur_round1 : ∀ N P (g : Sem ρ (cur N P)) (f' : Sem ρ N → Sem ρ P),
    R ρ (cur N P) g (curTo N P f') → RF ρ N P (curFrom N P g) f'
  | .top, _, _, _, h => fun _ _ _ => h
  | .prod N1 N2, P, g, f', h => fun x y hxy =>
      cur_round1 N2 P _ (fun y2 => f' (y.1, y2))
        (cur_round1 N1 (cur N2 P) g (fun y1 => curTo N2 P (fun y2 => f' (y1, y2))) h
          x.1 y.1 hxy.1) x.2 y.2 hxy.2
  | .atom _, _, _, _, h => h
  | .arr _ _, _, _, _, h => h

theorem cur_round2 : ∀ N P (f : Sem ρ N → Sem ρ P) (g' : Sem ρ (cur N P)),
    RF ρ N P f (curFrom N P g') → R ρ (cur N P) (curTo N P f) g'
  | .top, _, _, _, h => h () () trivial
  | .prod N1 N2, P, _, g', h =>
      cur_round2 N1 (cur N2 P) _ g' (fun x1 y1 h1 =>
        cur_round2 N2 P _ _ (fun x2 y2 h2 => h (x1, x2) (y1, y2) ⟨h1, h2⟩))
  | .atom _, _, _, _, h => h
  | .arr _ _, _, _, _, h => h

def distTo (N : Ty) : (M : Ty) → (Sem ρ N → Sem ρ M) → Sem ρ (dist N M)
  | .top, _ => ()
  | .prod M1 M2, f => (distTo N M1 (fun x => (f x).1), distTo N M2 (fun x => (f x).2))
  | .atom n, f => curTo N (.atom n) f
  | .arr A B, f => curTo N (.arr A B) f

def distFrom (N : Ty) : (M : Ty) → Sem ρ (dist N M) → Sem ρ N → Sem ρ M
  | .top, _, _ => ()
  | .prod M1 M2, g, x => (distFrom N M1 g.1 x, distFrom N M2 g.2 x)
  | .atom n, g, x => curFrom N (.atom n) g x
  | .arr A B, g, x => curFrom N (.arr A B) g x

theorem distTo_R (N : Ty) : ∀ M (f f' : Sem ρ N → Sem ρ M), RF ρ N M f f' →
    R ρ (dist N M) (distTo N M f) (distTo N M f')
  | .top, _, _, _ => trivial
  | .prod M1 M2, _, _, h =>
      ⟨distTo_R N M1 _ _ (fun x y hxy => (h x y hxy).1),
       distTo_R N M2 _ _ (fun x y hxy => (h x y hxy).2)⟩
  | .atom n, f, f', h => curTo_R N (.atom n) f f' h
  | .arr A B, f, f', h => curTo_R N (.arr A B) f f' h

theorem distFrom_R (N : Ty) : ∀ M (g g' : Sem ρ (dist N M)), R ρ (dist N M) g g' →
    RF ρ N M (distFrom N M g) (distFrom N M g')
  | .top, _, _, _ => fun _ _ _ => trivial
  | .prod M1 M2, _, _, h => fun x y hxy =>
      ⟨distFrom_R N M1 _ _ h.1 x y hxy, distFrom_R N M2 _ _ h.2 x y hxy⟩
  | .atom n, g, g', h => curFrom_R N (.atom n) g g' h
  | .arr A B, g, g', h => curFrom_R N (.arr A B) g g' h

theorem dist_round1 (N : Ty) : ∀ M (g : Sem ρ (dist N M)) (f' : Sem ρ N → Sem ρ M),
    R ρ (dist N M) g (distTo N M f') → RF ρ N M (distFrom N M g) f'
  | .top, _, _, _ => fun _ _ _ => trivial
  | .prod M1 M2, _, _, h => fun x y hxy =>
      ⟨dist_round1 N M1 _ _ h.1 x y hxy, dist_round1 N M2 _ _ h.2 x y hxy⟩
  | .atom n, g, f', h => cur_round1 N (.atom n) g f' h
  | .arr A B, g, f', h => cur_round1 N (.arr A B) g f' h

theorem dist_round2 (N : Ty) : ∀ M (f : Sem ρ N → Sem ρ M) (g' : Sem ρ (dist N M)),
    RF ρ N M f (distFrom N M g') → R ρ (dist N M) (distTo N M f) g'
  | .top, _, _, _ => trivial
  | .prod M1 M2, _, _, h =>
      ⟨dist_round2 N M1 _ _ (fun x y hxy => (h x y hxy).1),
       dist_round2 N M2 _ _ (fun x y hxy => (h x y hxy).2)⟩
  | .atom n, f, g', h => cur_round2 N (.atom n) f g' h
  | .arr A B, f, g', h => cur_round2 N (.arr A B) f g' h

/-- The two maps between a type and its normal form. -/
def nfMaps : (A : Ty) → (Sem ρ A → Sem ρ (nf A)) × (Sem ρ (nf A) → Sem ρ A)
  | .atom _ => (fun x => x, fun x => x)
  | .top => (fun x => x, fun x => x)
  | .prod A B =>
      (fun x => ((nfMaps A).1 x.1, (nfMaps B).1 x.2),
       fun u => ((nfMaps A).2 u.1, (nfMaps B).2 u.2))
  | .arr A B =>
      (fun f => distTo (nf A) (nf B) (fun u => (nfMaps B).1 (f ((nfMaps A).2 u))),
       fun g a => (nfMaps B).2 (distFrom (nf A) (nf B) g ((nfMaps A).1 a)))

def nfTo (A : Ty) : Sem ρ A → Sem ρ (nf A) := (nfMaps A).1
def nfFrom (A : Ty) : Sem ρ (nf A) → Sem ρ A := (nfMaps A).2

/-- The four properties of the maps to and from the normal form. -/
def Iso (ρ : Nat → Type) (A : Ty) : Prop :=
  (∀ x y, R ρ A x y → R ρ (nf A) (nfTo A x) (nfTo A y)) ∧
  (∀ u v, R ρ (nf A) u v → R ρ A (nfFrom A u) (nfFrom A v)) ∧
  (∀ x y, R ρ A x y → R ρ A (nfFrom A (nfTo A x)) y) ∧
  (∀ u v, R ρ (nf A) u v → R ρ (nf A) (nfTo A (nfFrom A u)) v)

/-- The maps to and from the normal form respect extensional equality and are inverse to each
other up to extensional equality. -/
theorem nf_iso : ∀ A, Iso ρ A
  | .atom _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  | .top => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
      fun _ _ _ => trivial⟩
  | .prod A B =>
      have a : Iso ρ A := nf_iso A
      have b : Iso ρ B := nf_iso B
      ⟨fun _ _ h => ⟨a.1 _ _ h.1, b.1 _ _ h.2⟩,
       fun _ _ h => ⟨a.2.1 _ _ h.1, b.2.1 _ _ h.2⟩,
       fun _ _ h => ⟨a.2.2.1 _ _ h.1, b.2.2.1 _ _ h.2⟩,
       fun _ _ h => ⟨a.2.2.2 _ _ h.1, b.2.2.2 _ _ h.2⟩⟩
  | .arr A B =>
      have a : Iso ρ A := nf_iso A
      have b : Iso ρ B := nf_iso B
      ⟨fun _ _ h => distTo_R (nf A) (nf B) _ _
          (fun u v huv => b.1 _ _ (h _ _ (a.2.1 u v huv))),
       fun g g' h => fun x y hxy =>
          b.2.1 _ _ (distFrom_R (nf A) (nf B) g g' h _ _ (a.1 x y hxy)),
       fun f f' h => fun x y hxy =>
          have hF : RF ρ (nf A) (nf B) (fun u => nfTo B (f (nfFrom A u)))
              (fun u => nfTo B (f' (nfFrom A u))) :=
            fun u v huv => b.1 _ _ (h _ _ (a.2.1 u v huv))
          have h1 := dist_round1 (nf A) (nf B) _ _ (distTo_R (nf A) (nf B) _ _ hF)
            (nfTo A x) (nfTo A y) (a.1 x y hxy)
          have h2 := b.2.1 _ _ h1
          have hy : R ρ A y y := R_right A x y hxy
          have h3 : R ρ B (f' (nfFrom A (nfTo A y))) (f' y) :=
            R_right (.arr A B) f f' h _ _ (a.2.2.1 y y hy)
          R_trans B _ _ _ h2 (b.2.2.1 _ _ h3),
       fun g g' h =>
          have hg : R ρ (dist (nf A) (nf B)) g g := R_left _ g g' h
          have hG : RF ρ (nf A) (nf B)
              (fun u => nfTo B (nfFrom B (distFrom (nf A) (nf B) g (nfTo A (nfFrom A u)))))
              (distFrom (nf A) (nf B) g) :=
            fun u v huv => b.2.2.2 _ _
              (distFrom_R (nf A) (nf B) g g hg _ _ (a.2.2.2 u v huv))
          R_trans _ _ _ _ (dist_round2 (nf A) (nf B) _ g hG) h⟩

end ArrowEquations

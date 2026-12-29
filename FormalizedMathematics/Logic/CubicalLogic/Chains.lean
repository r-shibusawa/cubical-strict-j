/-!
# Coloured join-semilattices without chains of four colours

Let `T` be a join-semilattice whose elements are coloured, and suppose that no chain
`a < b < c < d` has four different colours (`NoFourChain`). Let `r` be a least element of colour
`lam`, let `d` and `p` have the colour `one`, let `t` have the colour `two`, and let the join
`p ∨ t` have the colour `lamb`, where the four colours are different. Then

* `d < t` is impossible (`not_above`);
* if `t < d` and `p ∨ t ≠ d`, then `p ≤ d` is impossible (`not_below`);
* if `t < d`, then `p ∨ t ≠ p ∨ d` (`joins_differ`);
* if `t < d`, `p ∨ t ≠ d` and every colour is one of the four, then `p ∨ d` has the colour
  `lam` (`colour_of_join`).
-/

namespace CubicalLogic.Chains

variable {T κ : Type}

/-- The axioms of a join-semilattice, for an order `le` and a join `join`. -/
structure IsJoin (le : T → T → Prop) (join : T → T → T) : Prop where
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  left : ∀ a b, le a (join a b)
  right : ∀ a b, le b (join a b)
  least : ∀ {a b c}, le a c → le b c → le (join a b) c

/-- Four different colours. -/
def Distinct4 (a b c d : κ) : Prop := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- No chain `a < b < c < d` has four different colours. -/
def NoFourChain (le : T → T → Prop) (col : T → κ) : Prop :=
  ∀ a b c d, le a b → a ≠ b → le b c → b ≠ c → le c d → c ≠ d →
    ¬ Distinct4 (col a) (col b) (col c) (col d)

/-- Elements of different colours are different. -/
theorem ne_of_col {col : T → κ} {a b : T} {x y : κ} (ha : col a = x) (hb : col b = y)
    (h : x ≠ y) : a ≠ b :=
  fun e => h (by rw [← ha, ← hb, e])

section
variable {le : T → T → Prop} {join : T → T → T} {col : T → κ}
  {one two lam lamb : κ} {r d t p : T}

/-- The element `d` of colour `one` is not below the element `t` of colour `two`. -/
theorem not_above (J : IsJoin le join) (hc : NoFourChain le col)
    (h12 : one ≠ two) (h1l : one ≠ lam) (h1m : one ≠ lamb) (h2l : two ≠ lam) (h2m : two ≠ lamb)
    (hlm : lam ≠ lamb)
    (hr : ∀ x, le r x) (cr : col r = lam) (cd : col d = one) (ct : col t = two)
    (cj : col (join p t) = lamb) (hdt : le d t) : False := by
  apply hc r d t (join p t) (hr d) (ne_of_col cr cd (Ne.symm h1l)) hdt (ne_of_col cd ct h12)
    (J.right p t) (ne_of_col ct cj h2m)
  rw [cr, cd, ct, cj]
  exact ⟨Ne.symm h1l, Ne.symm h2l, hlm, h12, h1m, h2m⟩

/-- If `t < d` and `p ∨ t ≠ d`, then `p` is not below `d`. -/
theorem not_below (J : IsJoin le join) (hc : NoFourChain le col)
    (h12 : one ≠ two) (h1l : one ≠ lam) (h1m : one ≠ lamb) (h2l : two ≠ lam) (h2m : two ≠ lamb)
    (hlm : lam ≠ lamb)
    (hr : ∀ x, le r x) (cr : col r = lam) (cd : col d = one) (ct : col t = two)
    (cj : col (join p t) = lamb) (htd : le t d) (hne : join p t ≠ d) (hpd : le p d) : False := by
  apply hc r t (join p t) d (hr t) (ne_of_col cr ct (Ne.symm h2l)) (J.right p t)
    (ne_of_col ct cj h2m) (J.least hpd htd) hne
  rw [cr, ct, cj, cd]
  exact ⟨Ne.symm h2l, hlm, Ne.symm h1l, h2m, Ne.symm h12, Ne.symm h1m⟩

/-- If `t < d`, then the joins `p ∨ t` and `p ∨ d` are different. -/
theorem joins_differ (J : IsJoin le join) (hc : NoFourChain le col)
    (h12 : one ≠ two) (h1l : one ≠ lam) (h1m : one ≠ lamb) (h2l : two ≠ lam) (h2m : two ≠ lamb)
    (hlm : lam ≠ lamb)
    (hr : ∀ x, le r x) (cr : col r = lam) (cd : col d = one) (ct : col t = two)
    (cj : col (join p t) = lamb) (htd : le t d) (e : join p t = join p d) : False := by
  have hd : le d (join p t) := by rw [e]; exact J.right p d
  apply hc r t d (join p t) (hr t) (ne_of_col cr ct (Ne.symm h2l)) htd
    (ne_of_col ct cd (Ne.symm h12)) hd (ne_of_col cd cj h1m)
  rw [cr, ct, cd, cj]
  exact ⟨Ne.symm h2l, Ne.symm h1l, hlm, Ne.symm h12, h2m, h1m⟩

/-- If `t < d`, `p ∨ t ≠ d` and every colour is one of the four, then `p ∨ d` has the colour
`lam`. -/
theorem colour_of_join (J : IsJoin le join) (hc : NoFourChain le col)
    (h12 : one ≠ two) (h1l : one ≠ lam) (h1m : one ≠ lamb) (h2l : two ≠ lam) (h2m : two ≠ lamb)
    (hlm : lam ≠ lamb)
    (hall : ∀ x, col x = one ∨ col x = two ∨ col x = lam ∨ col x = lamb)
    (hr : ∀ x, le r x) (cr : col r = lam) (cd : col d = one) (ct : col t = two)
    (cp : col p = one) (cj : col (join p t) = lamb) (htd : le t d) (hne : join p t ≠ d) :
    col (join p d) = lam := by
  have hrt : r ≠ t := ne_of_col cr ct (Ne.symm h2l)
  have hju : le (join p t) (join p d) :=
    J.least (J.left p d) (J.trans htd (J.right p d))
  have hjne : join p t ≠ join p d := fun e =>
    joins_differ J hc h12 h1l h1m h2l h2m hlm hr cr cd ct cj htd e
  have hdu : d ≠ join p d := fun e =>
    not_below J hc h12 h1l h1m h2l h2m hlm hr cr cd ct cj htd hne
      (by rw [e]; exact J.left p d)
  rcases hall (join p d) with h | h | h | h
  · -- colour `one`: the chain r < t < p ∨ t < p ∨ d
    exfalso
    apply hc r t (join p t) (join p d) (hr t) hrt (J.right p t) (ne_of_col ct cj h2m) hju hjne
    rw [cr, ct, cj, h]
    exact ⟨Ne.symm h2l, hlm, Ne.symm h1l, h2m, Ne.symm h12, Ne.symm h1m⟩
  · -- colour `two`: the chain r < p < p ∨ t < p ∨ d
    exfalso
    apply hc r p (join p t) (join p d) (hr p) (ne_of_col cr cp (Ne.symm h1l)) (J.left p t)
      (ne_of_col cp cj h1m) hju hjne
    rw [cr, cp, cj, h]
    exact ⟨Ne.symm h1l, hlm, Ne.symm h2l, h1m, h12, Ne.symm h2m⟩
  · exact h
  · -- colour `lamb`: the chain r < t < d < p ∨ d
    exfalso
    apply hc r t d (join p d) (hr t) hrt htd (ne_of_col ct cd (Ne.symm h12)) (J.right p d) hdu
    rw [cr, ct, cd, h]
    exact ⟨Ne.symm h2l, Ne.symm h1l, hlm, Ne.symm h12, h2m, h1m⟩

end

end CubicalLogic.Chains

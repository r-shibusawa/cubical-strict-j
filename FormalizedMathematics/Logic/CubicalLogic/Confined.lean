/-!
# Two colours confined to transversal faces of a cube

Points of a cube are sequences of truth values. Let the coordinates be divided into two parts
by `part`. Suppose that the point `z` agrees with a point `abar` on the first part and the
point `t` agrees with `abar` on the second part. If `z` and `t` differ in at most one
coordinate `l`, then one of them agrees with `abar` everywhere (`adjacent_confined`).

The second statement concerns a path of four vertices whose ends have two different colours
`one` and `two` and whose inner vertices have one of these colours: one of its three edges
joins the two colours (`path_edge`).
-/

namespace CubicalLogic.Confined

/-- If `z` agrees with `abar` on the first part, `t` agrees with `abar` on the second part, and
`z`, `t` agree outside the coordinate `l`, then `z` or `t` agrees with `abar` everywhere. -/
theorem adjacent_confined (part z t abar : Nat → Bool) (l : Nat)
    (hz : ∀ j, part j = true → z j = abar j)
    (ht : ∀ j, part j = false → t j = abar j)
    (hzt : ∀ j, j ≠ l → z j = t j) :
    (∀ j, z j = abar j) ∨ (∀ j, t j = abar j) := by
  cases hl : part l with
  | true =>
    refine Or.inl (fun j => ?_)
    cases hj : part j with
    | true => exact hz j hj
    | false =>
      have hne : j ≠ l := fun e => by
        rw [e, hl] at hj
        exact Bool.noConfusion hj
      exact (hzt j hne).trans (ht j hj)
  | false =>
    refine Or.inr (fun j => ?_)
    cases hj : part j with
    | false => exact ht j hj
    | true =>
      have hne : j ≠ l := fun e => by
        rw [e, hl] at hj
        exact Bool.noConfusion hj
      exact (hzt j hne).symm.trans (hz j hj)

variable {κ : Type}

/-- An edge whose ends have the colours `one` and `two`, in some order. -/
def Edge12 (one two x y : κ) : Prop := (x = one ∧ y = two) ∨ (x = two ∧ y = one)

/-- In a path `a, b, c, d` with `a` of colour `one`, `d` of colour `two` and inner vertices of
these two colours, one of the three edges joins the two colours. -/
theorem path_edge {one two a b c d : κ} (ha : a = one) (hd : d = two)
    (hb : b = one ∨ b = two) (hc : c = one ∨ c = two) :
    Edge12 one two a b ∨ Edge12 one two b c ∨ Edge12 one two c d := by
  rcases hb with hb | hb
  · rcases hc with hc | hc
    · exact Or.inr (Or.inr (Or.inl ⟨hc, hd⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hb, hc⟩))
  · exact Or.inl (Or.inl ⟨ha, hb⟩)

end CubicalLogic.Confined

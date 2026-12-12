import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (t : ℕ) (c : Fin t → ℤ) (α : Fin t → ℚ), (∀ i, 0 < α i) →
    let q : ℕ := Finset.prod Finset.univ (fun i : Fin t => (α i).den)
    let w : ℕ → ℤ := fun n =>
      Finset.sum Finset.univ (fun i : Fin t => c i * ⌊(n : ℚ) * α i⌋)
    let d : ℤ := w q
    ∀ k : ℕ, 0 < k → ∀ x : ℤ, 0 ≤ x →
      ((∃ n : ℕ, w n = x) ∧ (∃ m : ℕ, w m = x + (k : ℤ))) ↔
        ∃ r : Fin q, ∃ s : Fin q,
          let a : ℤ := w r.val
          let b : ℤ := w s.val
          ((d ∣ b - a - (k : ℤ)) ∧ (d ∣ x - a) ∧
            ((0 < d ∧ max a (b - (k : ℤ)) ≤ x) ∨
              (d < 0 ∧ x ≤ min a (b - (k : ℤ))))) ∨
            (d = 0 ∧ (k : ℤ) = b - a ∧ x = a)

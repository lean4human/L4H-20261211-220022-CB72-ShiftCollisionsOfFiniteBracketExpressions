import Target

theorem Bracket.floorBlock (u : ℚ) (q : ℕ) (h : u.den ∣ q) (r j : ℕ) :
    ⌊((r + q * j : ℕ) : ℚ) * u⌋ = ⌊(r : ℚ) * u⌋ + ⌊(q : ℚ) * u⌋ * (j : ℤ) := by
  have hi : ∃ z : ℤ, (q : ℚ) * u = z := by
    obtain ⟨v, rfl⟩ := h
    refine ⟨u.num * (v : ℤ), ?_⟩
    push_cast
    rw [mul_right_comm, Rat.den_mul_eq_num]
  obtain ⟨z, hz⟩ := hi
  rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_right_comm (q : ℚ), hz,
    Int.floor_intCast, ← Int.cast_natCast (R := ℚ) j, ← Int.cast_mul, Int.floor_add_intCast]

theorem Bracket.image (w : ℕ → ℤ) (q : ℕ) (hq : 0 < q) (d : ℤ)
    (step : ∀ r j : ℕ, w (r + q * j) = w r + d * j) (y : ℤ) :
    (∃ n, w n = y) ↔ ∃ r : Fin q, ∃ j : ℕ, y - w r.val = d * j := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n % q, Nat.mod_lt n hq⟩, n / q, ?_⟩
    have h := step (n % q) (n / q)
    rw [Nat.mod_add_div] at h
    exact sub_eq_iff_eq_add'.mpr h
  · rintro ⟨r, j, hj⟩
    exact ⟨r.val + q * j, (step _ _).trans (sub_eq_iff_eq_add'.mp hj).symm⟩

theorem Bracket.quotient {d z : ℤ} (hd : d ∣ z)
    (hs : (0 < d ∧ 0 ≤ z) ∨ (d < 0 ∧ z ≤ 0)) :
    ∃ j : ℕ, z = d * j := by
  obtain ⟨v, rfl⟩ := hd
  have hv : 0 ≤ v := by
    by_contra! h
    rcases hs with ⟨hp, hz⟩ | ⟨hn, hz⟩
    · exact (mul_neg_of_pos_of_neg hp h).not_ge hz
    · exact (mul_pos_of_neg_of_neg hn h).not_ge hz
  exact ⟨v.toNat, by rw [Int.toNat_of_nonneg hv]⟩

-- The characterization in the manuscript, with the guard on both directions.
theorem Bracket.characterization (t : ℕ) (c : Fin t → ℤ) (α : Fin t → ℚ)
    (k : ℕ) (x : ℤ) :
    let q := ∏ i, (α i).den
    let w := fun n : ℕ => ∑ i, c i * ⌊(n : ℚ) * α i⌋
    let d := w q
    ((∃ n, w n = x) ∧ (∃ m, w m = x + k)) ↔
      ∃ r s : Fin q,
        let a := w r.val
        let b := w s.val
        ((d ∣ b - a - k) ∧ (d ∣ x - a) ∧
          ((0 < d ∧ max a (b - k) ≤ x) ∨ (d < 0 ∧ x ≤ min a (b - k)))) ∨
          (d = 0 ∧ (k : ℤ) = b - a ∧ x = a) := by
  intro q w d
  have hq : 0 < q := Finset.prod_pos fun i _ => (α i).den_pos
  have step (r j : ℕ) : w (r + q * j) = w r + d * j := by
    dsimp only [d, w]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (α i).den ∣ q :=
      Finset.dvd_prod_of_mem (fun l => (α l).den) (Finset.mem_univ i)
    rw [Bracket.floorBlock _ q hi, mul_add, mul_assoc]
  rw [Bracket.image w q hq d step, Bracket.image w q hq d step]
  constructor
  · rintro ⟨⟨r, i, hi⟩, s, j, hj⟩
    refine ⟨r, s, ?_⟩
    dsimp only
    by_cases h : d = 0
    · rw [h, zero_mul] at hi hj
      exact Or.inr ⟨h, by omega, by omega⟩
    left
    have he : w s.val - w r.val - k = (x - w r.val) - (x + k - w s.val) := by omega
    refine ⟨?_, ⟨i, hi⟩, ?_⟩
    · rw [he]
      exact dvd_sub (show d ∣ x - w r.val from ⟨i, hi⟩)
        (show d ∣ x + k - w s.val from ⟨j, hj⟩)
    rcases lt_or_gt_of_ne h with hn | hp
    · have h₁ := mul_nonpos_of_nonpos_of_nonneg hn.le (Int.natCast_nonneg i)
      have h₂ := mul_nonpos_of_nonpos_of_nonneg hn.le (Int.natCast_nonneg j)
      exact Or.inr ⟨hn, le_min (by omega) (by omega)⟩
    · have h₁ := mul_nonneg hp.le (Int.natCast_nonneg i)
      have h₂ := mul_nonneg hp.le (Int.natCast_nonneg j)
      exact Or.inl ⟨hp, max_le (by omega) (by omega)⟩
  · rintro ⟨r, s, h⟩
    dsimp only at h
    refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
    · rcases h with ⟨_, hd, hs⟩ | ⟨hz, _, hx⟩
      · exact Bracket.quotient hd (by omega)
      · exact ⟨0, by simp only [Nat.cast_zero, mul_zero]; omega⟩
    · rcases h with ⟨he, hd, hs⟩ | ⟨hz, hk, hx⟩
      · have hy : d ∣ x + k - w s.val := by
          rw [show x + k - w s.val = (x - w r.val) - (w s.val - w r.val - k) by omega]
          exact dvd_sub hd he
        exact Bracket.quotient hy (by omega)
      · exact ⟨0, by simp only [Nat.cast_zero, mul_zero]; omega⟩

-- The frozen proposition places the guard inside the left side of the equivalence.
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have bad := h 0 (fun _ => 0) (fun _ => 1) (by simp) 1 (by decide) (-1)
  have rhs := bad.mp (fun hn => by omega)
  simp at rhs

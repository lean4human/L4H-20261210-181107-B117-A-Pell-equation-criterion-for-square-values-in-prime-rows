import Target

open Finset

private theorem sum_scaled (a : ℤ) (j : ℕ) :
    12 * (∑ k ∈ range j, (a - (k : ℤ)) ^ 2 * (k : ℤ)) =
      6 * a ^ 2 * j * ((j : ℤ) - 1) -
        4 * a * j * ((j : ℤ) - 1) * (2 * (j : ℤ) - 1) +
        3 * (j : ℤ) ^ 2 * ((j : ℤ) - 1) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private theorem prime_row_scaled (p : ℕ) (hp : p.Prime) :
    12 * (a320043 (p - 1) : ℤ) = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - 1) := by
  have hsub : p - 1 + 1 = p := by have := hp.pos; omega
  have hexpand : a320043 (p - 1) = ∑ k ∈ Icc 1 (p - 1), (p - k) ^ 2 * k := by
    unfold a320043
    simp only [hsub]
    apply sum_congr rfl
    intro k hk
    have hkpos : 0 < k := by have := mem_Icc.mp hk; omega
    have hklt : k < p := by have := mem_Icc.mp hk; omega
    have hn : ¬ p ∣ k := fun hd => (not_le_of_gt hklt) (Nat.le_of_dvd hkpos hd)
    have hg := (hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one
    rw [Nat.gcd_sub_self_left hklt.le, hg, one_pow, Nat.div_one]
  rw [hexpand, Nat.cast_sum]
  have hi (k : ℕ) (hk : k ∈ Icc 1 (p - 1)) : k ≤ p := by
    have := mem_Icc.mp hk
    omega
  have hsum :
      (∑ k ∈ Icc 1 (p - 1), (((p - k) ^ 2 * k : ℕ) : ℤ)) =
        ∑ k ∈ range p, ((p : ℤ) - k) ^ 2 * k := by
    calc
      _ = ∑ k ∈ Icc 1 (p - 1), ((p : ℤ) - k) ^ 2 * k := by
        apply sum_congr rfl
        intro k hk
        push_cast [Nat.cast_sub (hi k hk)]
        rfl
      _ = _ := by
        apply sum_subset
        · intro k hk
          have := mem_Icc.mp hk
          exact mem_range.mpr (by omega)
        · intro k hk hk'
          have hlt := mem_range.mp hk
          have hk0 : k = 0 := by
            by_contra h
            apply hk'
            exact mem_Icc.mpr (by omega)
          simp [hk0]
  rw [hsum, sum_scaled]
  ring

private theorem not_prime_divides_twelve {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ¬ p ∣ 12 := by
  intro h
  have ht : 12 = 2 * (2 * 3) := by decide
  rw [ht] at h
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp h5
  have hscale := prime_row_scaled p hp
  have hpZ : 5 ≤ (p : ℤ) := by exact_mod_cast h5
  have hpZ0 : (p : ℤ) ^ 2 ≠ 0 := by positivity
  have hreverse (y : ℤ) (hy : (p : ℤ) ^ 2 - 12 * y ^ 2 = 1) :
      (a320043 (p - 1) : ℤ) = ((p : ℤ) * y) ^ 2 := by
    have he : (p : ℤ) ^ 2 - 1 = 12 * y ^ 2 := by linarith
    rw [he] at hscale
    apply mul_left_cancel₀ (show (12 : ℤ) ≠ 0 by decide)
    calc
      _ = (p : ℤ) ^ 2 * (12 * y ^ 2) := hscale
      _ = _ := by ring
  refine ⟨⟨?_, ?_⟩, fun y _ hy => hreverse y hy⟩
  · rintro ⟨m, hm⟩
    have hs : 12 * (m : ℤ) ^ 2 = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - 1) := by
      simpa [hm, pow_two] using hscale
    have hsN : 12 * m ^ 2 = p ^ 2 * (p ^ 2 - 1) := by
      have hpow : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hp.ne_zero)
      exact_mod_cast hs
    have hdiv : p ∣ 12 * m ^ 2 := by
      rw [hsN, pow_two, mul_assoc]
      exact dvd_mul_right _ _
    have hmdiv := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hdiv).resolve_left
      (not_prime_divides_twelve hp h5))
    obtain ⟨y, rfl⟩ := hmdiv
    push_cast at hs
    have hc :
        (p : ℤ) ^ 2 * (12 * (y : ℤ) ^ 2) = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - 1) := by
      linear_combination hs
    have hy := mul_left_cancel₀ hpZ0 hc
    refine ⟨(y : ℤ), ?_, by linarith⟩
    by_contra hn
    have hz : y = 0 := by omega
    simp [hz] at hy
    nlinarith
  · rintro ⟨y, hy, he⟩
    have hy0 : 0 ≤ y := by omega
    refine ⟨p * y.toNat, ?_⟩
    have hh := hreverse y he
    rw [← Int.toNat_of_nonneg hy0] at hh
    exact_mod_cast (by simpa [pow_two] using hh :
      (a320043 (p - 1) : ℤ) = ((p : ℤ) * (y.toNat : ℤ)) * ((p : ℤ) * (y.toNat : ℤ)))

import Mathlib

open scoped BigOperators

namespace PeakPathMoments

/-- Compare the second power sums using the first two coefficients of the
numerator, denominator and the Laurent expansion at infinity. -/
theorem relative_square_sum
    (e₁ e₂ a₁ a₂ pathSum pathSq detours : ℝ)
    (h₁ : pathSum = e₁ - a₁)
    (h₂ : (pathSum ^ 2 + pathSq) / 2 + detours =
      e₁ ^ 2 - e₂ - a₁ * e₁ + a₂) :
    (e₁ ^ 2 - 2 * e₂) - (a₁ ^ 2 - 2 * a₂) = pathSq + 2 * detours := by
  rw [h₁] at h₂
  nlinarith only [h₂]

/-- The third relative power sum counts the endpoint degrees of all possible
single backtracks, after the lower-order Laurent terms cancel. -/
theorem relative_cube_sum
    (e₁ e₂ e₃ a₁ a₂ a₃ pathSum pathSq pathCube detours endpointSum : ℝ)
    (h₁ : pathSum = e₁ - a₁)
    (h₂ : (pathSum ^ 2 + pathSq) / 2 + detours =
      e₁ ^ 2 - e₂ - a₁ * e₁ + a₂)
    (h₃ : (pathSum ^ 3 + 3 * pathSum * pathSq + 2 * pathCube) / 6 +
      detours * pathSum + endpointSum =
      e₁ ^ 3 - 2 * e₁ * e₂ + e₃ - a₁ * (e₁ ^ 2 - e₂) + a₂ * e₁ - a₃) :
    (e₁ ^ 3 - 3 * e₁ * e₂ + 3 * e₃) - (a₁ ^ 3 - 3 * a₁ * a₂ + 3 * a₃) =
      pathCube + 3 * endpointSum := by
  have hsq := relative_square_sum e₁ e₂ a₁ a₂ pathSum pathSq detours h₁ h₂
  have hpathSq : pathSq = (e₁ ^ 2 - 2 * e₂) - (a₁ ^ 2 - 2 * a₂) - 2 * detours := by
    linarith
  rw [h₁, hpathSq] at h₃
  nlinarith only [h₃]

/-- The path degree sum and square sum obey Cauchy–Schwarz. -/
theorem path_degree_cauchy {n : ℕ} (q : Fin n → ℝ) :
    (∑ i, q i) ^ 2 ≤ n * ∑ i, q i ^ 2 := by
  simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := q))

/-- Below order 1200, five increasing positive poles with the sign pattern
of the distance-four linear-numerator case have only two possibilities. -/
theorem five_poles_below_1200 (a b c d e : ℕ)
    (ha : 2 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (haParity : a % 2 = 0) (hbParity : b % 2 = 1) (hcParity : c % 2 = 0)
    (hdParity : d % 2 = 1) (heParity : e % 2 = 0)
    (hprod : a * b * c * d * e < 1200) :
    a = 2 ∧ b = 3 ∧ c = 4 ∧ d = 5 ∧ (e = 6 ∨ e = 8) := by
  have ha' : a = 2 := by
    by_contra hn
    have ha₄ : 4 ≤ a := by omega
    have hc' : 4 * 5 * 6 * 7 * 8 ≤ a * b * c * d * e := by
      gcongr <;> omega
    omega
  have hb' : b = 3 := by
    by_contra hn
    have hb₅ : 5 ≤ b := by omega
    have hc' : 2 * 5 * 6 * 7 * 8 ≤ a * b * c * d * e := by
      gcongr <;> omega
    omega
  have hc' : c = 4 := by
    by_contra hn
    have hc₆ : 6 ≤ c := by omega
    have h : 2 * 3 * 6 * 7 * 8 ≤ a * b * c * d * e := by
      gcongr <;> omega
    omega
  have hd' : d = 5 := by
    by_contra hn
    have hd₇ : 7 ≤ d := by omega
    have h : 2 * 3 * 4 * 7 * 8 ≤ a * b * c * d * e := by
      gcongr <;> omega
    omega
  subst a b c d
  exact ⟨rfl, rfl, rfl, rfl, by omega⟩

/-- For distance four and exactly five positive poles, the first two relative
power sums exclude both pole lists with product below 1200. -/
theorem order_ge_1200_of_five_poles (a b c d e : ℕ) (q : Fin 5 → ℝ)
    (ha : 2 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (haParity : a % 2 = 0) (hbParity : b % 2 = 1) (hcParity : c % 2 = 0)
    (hdParity : d % 2 = 1) (heParity : e % 2 = 0)
    (hsum : (∑ i, q i) = (a : ℝ) + b + c + d + e - 1)
    (hsquare : (∑ i, q i ^ 2) + 2 * ((∑ i, q i) - 4) =
      (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2 + (e : ℝ) ^ 2 - 1) :
    1200 ≤ a * b * c * d * e := by
  by_contra! hprod
  obtain ⟨rfl, rfl, rfl, rfl, rfl | rfl⟩ :=
    five_poles_below_1200 a b c d e ha hab hbc hcd hde
      haParity hbParity hcParity hdParity heParity hprod
  all_goals
    have hc := path_degree_cauchy q
    rw [hsum] at hc hsquare
    norm_num at hc hsquare
    linarith

end PeakPathMoments

#print axioms PeakPathMoments.relative_square_sum
#print axioms PeakPathMoments.relative_cube_sum
#print axioms PeakPathMoments.order_ge_1200_of_five_poles

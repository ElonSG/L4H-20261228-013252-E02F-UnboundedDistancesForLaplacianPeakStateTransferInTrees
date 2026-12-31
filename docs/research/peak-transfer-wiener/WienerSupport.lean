import Lean

namespace WienerSupport

/-- Linear coefficient in a product of factors `X + x`. -/
def linearCoeff : List Int → Int
  | [] => 0
  | x :: xs => xs.prod + x * linearCoeff xs

theorem linearCoeff_append (xs ys : List Int) :
    linearCoeff (xs ++ ys) = linearCoeff xs * ys.prod + xs.prod * linearCoeff ys := by
  induction xs with
  | nil => simp [linearCoeff]
  | cons x xs ih =>
    simp only [List.cons_append, linearCoeff, List.prod_append, List.prod_cons, ih]
    grind

theorem pow_dvd_prod (p : Int) (xs : List Int) (h : ∀ x ∈ xs, p ∣ x) :
    p ^ xs.length ∣ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simpa [Int.pow_succ'] using Int.mul_dvd_mul hx hxs

theorem pow_dvd_linearCoeff (p : Int) (xs : List Int) (h : ∀ x ∈ xs, p ∣ x) :
    p ^ (xs.length - 1) ∣ linearCoeff xs := by
  induction xs with
  | nil => simp [linearCoeff]
  | cons x xs ih =>
    cases xs with
    | nil => simp [linearCoeff]
    | cons y ys =>
      have hx := h x (by simp)
      have htail : ∀ z ∈ y :: ys, p ∣ z := fun z hz => h z (by simp [hz])
      have hprod := pow_dvd_prod p (y :: ys) htail
      have hlinear := Int.mul_dvd_mul hx (ih htail)
      have hlinear' : p ^ (y :: ys).length ∣ x * linearCoeff (y :: ys) := by
        simpa [Int.pow_succ'] using hlinear
      simpa [linearCoeff] using Int.dvd_add hprod hlinear'

/-- The prefactor is represented by its constant and linear coefficients. -/
def scaledLinearCoeff (k₀ k₁ : Int) (xs : List Int) : Int :=
  k₀ * linearCoeff xs + k₁ * xs.prod

theorem pow_dvd_with_prefix (p k₀ k₁ : Int) (xs ys : List Int)
    (h : ∀ x ∈ xs, p ∣ x) :
    p ^ (xs.length - 1) ∣ scaledLinearCoeff k₀ k₁ (xs ++ ys) := by
  have hprod : p ^ (xs.length - 1) ∣ xs.prod := by
    apply Int.dvd_trans _ (pow_dvd_prod p xs h)
    cases xs with
    | nil => simp
    | cons x xs => simp only [List.length_cons, Nat.add_sub_cancel, Int.pow_succ']; exact Int.dvd_mul_of_dvd_right (Int.dvd_refl _)
  have hlinear := pow_dvd_linearCoeff p xs h
  have hconst : p ^ (xs.length - 1) ∣ xs.prod * ys.prod := Int.dvd_mul_of_dvd_left hprod
  have hsum : p ^ (xs.length - 1) ∣ linearCoeff xs * ys.prod + xs.prod * linearCoeff ys :=
    Int.dvd_add (Int.dvd_mul_of_dvd_left hlinear) (Int.dvd_mul_of_dvd_left hprod)
  simpa only [scaledLinearCoeff, linearCoeff_append, List.prod_append] using
    Int.dvd_add (Int.dvd_mul_of_dvd_right hsum) (Int.dvd_mul_of_dvd_right hconst)

theorem odd_prod (xs : List Int) (h : ∀ x ∈ xs, x % 2 = 1) : xs.prod % 2 = 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.prod_cons, Int.mul_emod x, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    decide

theorem odd_with_one_even (k₀ k₁ x : Int) (xs : List Int)
    (hk : k₀ % 2 = 1) (hx : x % 2 = 0) (hxs : ∀ y ∈ xs, y % 2 = 1) :
    scaledLinearCoeff k₀ k₁ (x :: xs) % 2 = 1 := by
  have hp := odd_prod xs hxs
  have hm₁ : (x * linearCoeff xs) % 2 = 0 := by
    rw [Int.mul_emod x, hx, Int.zero_mul]
    decide
  have hm₂ : (x * xs.prod) % 2 = 0 := by
    rw [Int.mul_emod x, hx, Int.zero_mul]
    decide
  have hl : (xs.prod + x * linearCoeff xs) % 2 = 1 := by omega
  have hm₃ : (k₀ * (xs.prod + x * linearCoeff xs)) % 2 = 1 := by
    rw [Int.mul_emod k₀, hk, hl]
    decide
  have hm₄ : (k₁ * (x * xs.prod)) % 2 = 0 := by
    rw [Int.mul_emod k₁, hm₂, Int.mul_zero]
    decide
  simp only [scaledLinearCoeff, linearCoeff, List.prod_cons]
  omega

theorem at_least_three_even_poles (distance evenCount : Nat) (hd : 4 ≤ distance)
    (hOdd : evenCount % 2 = 1) (hSigns : distance ≤ 2 * evenCount + 1) : 3 ≤ evenCount := by
  omega

theorem near_minimal_even_poles (distance evenCount : Nat) (hd : 2 ≤ distance)
    (hOdd : evenCount % 2 = 1)
    (hSigns : evenCount = distance + 1 ∨ evenCount = (distance + 2) / 2) :
    3 ≤ evenCount := by
  omega

theorem even_bipartition (a b : Int) (hOrder : (a + b) % 2 = 0) (hWiener : (a * b) % 2 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 := by
  have hProduct := Int.mul_emod a b 2
  have hParity : a % 2 = b % 2 := by omega
  by_cases ha : a % 2 = 0
  · exact ⟨ha, hParity ▸ ha⟩
  · have haOdd : a % 2 = 1 := by omega
    have hbOdd : b % 2 = 1 := hParity ▸ haOdd
    rw [hWiener, haOdd, hbOdd] at hProduct
    contradiction

/-- Conditional on the strict ordering, residue sign parities and support product. -/
theorem poles_at_order_1200 (a b c d e : Nat)
    (ha : a % 2 = 0) (hb : b % 2 = 1) (hc : c % 2 = 0)
    (hd : d % 2 = 1) (he : e % 2 = 0)
    (haPos : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hOrder : a * b * c * d * e = 1200) :
    a = 2 ∧ b = 3 ∧ c = 4 ∧ d = 5 ∧ e = 10 := by
  have lowerBounds (w x y z t : Nat)
      (hw : w ≤ a) (hx : x ≤ b) (hy : y ≤ c) (hz : z ≤ d) (ht : t ≤ e) :
      w * x * y * z * t ≤ 1200 := by
    rw [← hOrder]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw hx) hy) hz) ht
  have hA : a = 2 := by
    by_cases h : a = 2
    · exact h
    · have hLimit := lowerBounds 4 5 6 7 8 (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  have hB : b = 3 := by
    by_cases h : b = 3
    · exact h
    · have hLimit := lowerBounds 2 5 6 7 8 (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  have hC : c = 4 := by
    by_cases h : c = 4
    · exact h
    · have hLimit := lowerBounds 2 3 6 7 8 (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  have hD : d = 5 := by
    by_cases h : d = 5
    · exact h
    · have hLimit := lowerBounds 2 3 4 7 8 (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  have hE : e = 10 := by
    rw [hA, hB, hC, hD] at hOrder
    omega
  exact ⟨hA, hB, hC, hD, hE⟩

theorem wiener_mod_eight_at_order_1200 (k₀ k₁ : Int) (h : k₀ = -1 ∨ k₀ = 1) :
    scaledLinearCoeff k₀ k₁ [-2, -3, -4, -5, -10] % 8 = 4 := by
  change (k₀ * 1660 + k₁ * (-1200)) % 8 = 4
  omega

/-- The list specifies one of the two component sizes at each edge of a 1,200-vertex tree. -/
def componentSizes : List Nat := [1183, 1185, 1190, 1194, 1181, 1107, 2] ++ List.replicate 1192 1

def wienerFromCuts : Nat := (componentSizes.map fun size => size * (1200 - size)).sum

/-- The five path degrees were calculated from the pendant attachments. -/
def pathDegrees : List Nat := [3, 3, 6, 5, 6]

def candidatePoles : List Nat := [2, 3, 4, 5, 10]

set_option maxRecDepth 6000 in
theorem example_checks :
    componentSizes.length = 1199 ∧
    candidatePoles.prod = 1200 ∧
    pathDegrees.sum + 1 = candidatePoles.sum ∧
    (pathDegrees.map (fun degree => degree ^ 2)).sum + 1 + 2 * (pathDegrees.sum - 4) =
      (candidatePoles.map (fun pole => pole ^ 2)).sum ∧
    (pathDegrees.map (fun degree => degree ^ 3)).sum + 1 +
        3 * ((pathDegrees.map (fun degree => degree ^ 2)).sum + 14 + 75) =
      (candidatePoles.map (fun pole => pole ^ 3)).sum ∧
    wienerFromCuts = 1613944 ∧
    wienerFromCuts % 8 = 0 := by
  decide

#print axioms pow_dvd_with_prefix
#print axioms odd_with_one_even
#print axioms near_minimal_even_poles
#print axioms even_bipartition
#print axioms poles_at_order_1200
#print axioms wiener_mod_eight_at_order_1200
#print axioms example_checks

end WienerSupport

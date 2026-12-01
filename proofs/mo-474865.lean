import OMAStatements.S_mo_474865

/-!
# Dyadic sums of a signed Stirling recurrence

Source: https://mathoverflow.net/questions/474865
Credit: @jarik1999 with OpenAI Codex, 1 December 2026.
Formal statement: @romechenko, Left to Solve PR 113558.

A zero bit shifts the moment sequence and subtracts the diagonal weight q*j.
A one bit multiplies coordinate j by j. Summing both digit actions and solving
the resulting first-order formal differential equation yields the claimed EGF.
The unweighted case is recorded in OEIS A329369. The weighted mask recurrence
of MathOverflow 445990 gives a related closed sum (Left to Solve PR 38682).
-/

open Finset PowerSeries
open scoped BigOperators
noncomputable section
namespace DyadicStirling

abbrev Vec := ℕ → ℤ

def step (a : ℤ) (u : Vec) (j : ℕ) : ℤ := u (j + 1) + a * j * u j
def right (u : Vec) (j : ℕ) : ℤ := j * u j
def moment (a : ℤ) (n : ℕ) (u : Vec) : ℤ := ((step a)^[n] u) 0
def start (q : ℤ) : Vec
  | 0 => 1
  | n + 1 => (1 + q * n) * start q n
def rowS (a : ℤ) (n k : ℕ) : ℤ := a ^ (n - k) * (Nat.stirlingSecond n k : ℤ)
def rowC (a : ℤ) (n k : ℕ) : ℤ := (-a) ^ (n - k) * (Nat.stirlingFirst n k : ℤ)
def egf (u : Vec) : PowerSeries ℚ := PowerSeries.mk fun n => (u n : ℚ) / n.factorial

def recurrence (q : ℕ) (b : Vec) : Prop :=
  b 0 = 1 ∧ ∀ m n k : ℕ,
    b (2 ^ m * (2 ^ n * (2 * k + 1) - 1)) =
      ∑ i ∈ Icc 1 (m + 1), b (2 ^ i * k) * (-(q : ℤ)) ^ (m + 1 - i) *
        ∑ j ∈ Icc i (m + 1), (j : ℤ) ^ n *
          ((-1 : ℤ) ^ (j - i) * (Nat.stirlingFirst j i : ℤ)) * (Nat.stirlingSecond (m + 1) j : ℤ)

def partialEGF (b : Vec) : PowerSeries ℚ := PowerSeries.mk fun
  | 0 => 1
  | n + 1 => (↑(∑ k ∈ range (2 ^ n), b k) : ℚ) / (n + 1).factorial

def exponent (q : ℕ) : PowerSeries ℚ := PowerSeries.mk fun
  | 0 => 0
  | n + 1 => (∑ k ∈ range (n + 1), (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) *
      ((q : ℚ) - 1) ^ (n - k)) / (n + 1).factorial

/-! ## Changing between moments and coordinates -/

/-- Updating a triangular row before pairing it with a vector. -/
theorem sum_update (n : ℕ) (s t d u : Vec) (hz : t 0 = d 0 * s 0)
    (he : s (n + 1) = 0) (hs : ∀ i, t (i + 1) = s i + d (i + 1) * s (i + 1)) :
    ∑ i ∈ range (n + 2), t i * u i = ∑ i ∈ range (n + 1), s i * (u (i + 1) + d i * u i) := by
  rw [sum_range_succ']
  simp only [hs, hz, add_mul, mul_add, sum_add_distrib]
  rw [add_assoc, ← sum_range_succ' (fun i => d i * s i * u i), sum_range_succ (fun i => d i * s i * u i)]
  simp [he, mul_comm, mul_left_comm]

theorem weighted_split (a c v w : ℤ) (n k : ℕ) (hw : n ≤ k → w = 0) :
    a ^ (n - k) * (c * w + v) = a ^ (n - k) * v + (a * c) * (a ^ (n - (k + 1)) * w) := by
  by_cases hk : k < n
  · rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]; ring
  · simp [hw (by omega)]

theorem rowS_succ (a : ℤ) (n k : ℕ) :
    rowS a (n + 1) (k + 1) = rowS a n k + (a * (k + 1 : ℕ)) * rowS a n (k + 1) := by
  simpa only [rowS, Nat.add_sub_add_right, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul] using
    weighted_split a (k + 1 : ℕ) (Nat.stirlingSecond n k) (Nat.stirlingSecond n (k + 1)) n k
      (fun hk => by simp [Nat.stirlingSecond_eq_zero_of_lt (show n < k + 1 by omega)])

theorem rowC_succ (a : ℤ) (n k : ℕ) :
    rowC a (n + 1) (k + 1) = rowC a n k + ((-a) * n) * rowC a n (k + 1) := by
  simpa only [rowC, Nat.add_sub_add_right, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul] using
    weighted_split (-a) n (Nat.stirlingFirst n k) (Nat.stirlingFirst n (k + 1)) n k
      (fun hk => by simp [Nat.stirlingFirst_eq_zero_of_lt (show n < k + 1 by omega)])

theorem moment_formula (a : ℤ) (n : ℕ) (u : Vec) :
    moment a n u = ∑ k ∈ range (n + 1), rowS a n k * u k := by
  induction n generalizing u
  · simp [moment, rowS]
  · rename_i n ih
    change moment a n (step a u) = _
    rw [ih]
    exact (sum_update n (rowS a n) (rowS a (n + 1)) (fun i => a * i) u (by simp [rowS])
      (by simp [rowS, Nat.stirlingSecond_eq_zero_of_lt]) (rowS_succ a n)).symm

theorem inverse_formula (a : ℤ) (n : ℕ) (u : Vec) :
    u n = ∑ i ∈ range (n + 1), rowC a n i * moment a i u := by
  induction n generalizing u
  · simp [rowC, moment]
  · rename_i n ih
    have hz : rowC a (n + 1) 0 = (-a * n) * rowC a n 0 := by cases n <;> simp [rowC]
    rw [sum_update n (rowC a n) (rowC a (n + 1)) (fun _ => -a * n) (fun i => moment a i u) hz
      (by simp [rowC, Nat.stirlingFirst_eq_zero_of_lt]) (rowC_succ a n)]
    simp only [mul_add, sum_add_distrib]
    simp_rw [show ∀ i, rowC a n i * (-a * n * moment a i u) = (-a * n) * (rowC a n i * moment a i u) by intro i; ring]
    change u (n + 1) = (∑ i ∈ range (n + 1), rowC a n i * moment a i (step a u)) + _
    rw [← mul_sum, ← ih, ← ih]
    simp [step]

theorem right_iter (n : ℕ) (u : Vec) (j : ℕ) :
    (right^[n] u) j = (j : ℤ) ^ n * u j := by
  induction n generalizing u
  · simp
  · rename_i n ih
    rw [Function.iterate_succ_apply, ih, pow_succ]
    simp [right, mul_assoc]

theorem drop_zero (n : ℕ) (f : Vec) (h : f 0 = 0) :
    ∑ i ∈ range (n + 1), f i = ∑ i ∈ Ico 1 (n + 1), f i := by
  simpa [h] using (sum_range_add_sum_Ico f (show 1 ≤ n + 1 by omega)).symm

theorem row_product (a : ℤ) (p j i : ℕ) (hj : j ≤ p) (hi : i ≤ j) :
    rowS a p j * rowC a j i =
      a ^ (p - i) * ((-1 : ℤ) ^ (j - i) * (Nat.stirlingFirst j i : ℤ)) * (Nat.stirlingSecond p j : ℤ) := by
  simp only [rowS, rowC, neg_eq_neg_one_mul a, mul_pow]
  rw [show p - i = (p - j) + (j - i) by omega, pow_add]
  ring

theorem run_formula (a : ℤ) (m n : ℕ) (u : Vec) :
    moment a (m + 1) (right^[n] u) =
      ∑ i ∈ Icc 1 (m + 1), moment a i u * a ^ (m + 1 - i) *
        ∑ j ∈ Icc i (m + 1), (j : ℤ) ^ n * ((-1 : ℤ) ^ (j - i) * (Nat.stirlingFirst j i : ℤ)) *
          (Nat.stirlingSecond (m + 1) j : ℤ) := by
  have interval (l h : ℕ) : Icc l h = Ico l (h + 1) := by ext i; simp only [mem_Icc, mem_Ico]; omega
  rw [moment_formula, drop_zero (m + 1) _ (by simp [rowS])]
  simp_rw [interval, right_iter, mul_sum]
  rw [sum_Ico_Ico_comm]
  apply sum_congr rfl
  intro j hj
  have hjp := mem_Ico.mp hj
  have hc : rowC a j 0 = 0 := by obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega); simp [rowC]
  rw [inverse_formula a j u, drop_zero j _ (by simp [hc])]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i hi
  have ht := row_product a (m + 1) j i (by omega) (by have := mem_Ico.mp hi; omega)
  linear_combination (j : ℤ) ^ n * moment a i u * ht

/-! ## Binary digits and dyadic sums -/

def vector (q : ℤ) : ℕ → Vec :=
  Nat.binaryRec (motive := fun _ => Vec) (start q)
    (fun bit _ v => if bit then right v else step (-q) v)

def value (q : ℤ) (k : ℕ) : ℤ := vector q k 1

theorem start_fixed (q : ℤ) : step (-q) (start q) = start q := by
  funext j
  simp only [step, start]
  ring

theorem vector_bit (q : ℤ) (b : Bool) (k : ℕ) :
    vector q (Nat.bit b k) = if b then right (vector q k) else step (-q) (vector q k) := by
  exact Nat.binaryRec_eq (bit := fun bit _ v => if bit then right v else step (-q) v) b k (Or.inl (start_fixed q))

theorem vector_even (q : ℤ) (k : ℕ) : vector q (2 * k) = step (-q) (vector q k) := by
  simpa [Nat.bit, two_mul] using vector_bit q false k

theorem vector_odd (q : ℤ) (k : ℕ) : vector q (2 * k + 1) = right (vector q k) := by
  simpa [Nat.bit, two_mul] using vector_bit q true k

theorem vector_pow (q : ℤ) (m k : ℕ) :
    vector q (2 ^ m * k) = (step (-q))^[m] (vector q k) := by
  induction m
  · simp
  · rename_i m ih
    rw [pow_succ', Nat.mul_assoc, vector_even, ih, Function.iterate_succ_apply']

theorem vector_run (q : ℤ) (n k : ℕ) :
    vector q (2 ^ n * (2 * k + 1) - 1) = right^[n] (vector q (2 * k)) := by
  induction n
  · simp
  · rename_i n ih
    have hp : 0 < 2 ^ n * (2 * k + 1) := by positivity
    rw [pow_succ', Nat.mul_assoc,
      show 2 * (2 ^ n * (2 * k + 1)) - 1 = 2 * (2 ^ n * (2 * k + 1) - 1) + 1 by omega,
      vector_odd, ih, Function.iterate_succ_apply']

theorem value_pow (q : ℤ) (m k : ℕ) :
    value q (2 ^ m * k) = moment (-q) (m + 1) (vector q k) := by
  simp [value, vector_pow, moment, Function.iterate_succ_apply', step]

theorem value_rec (q : ℕ) : recurrence q (value q) := by
  constructor
  · simp [value, vector, start]
  · intro m n k
    rw [value_pow, vector_run, run_formula]
    apply sum_congr rfl
    intro i hi
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by have := mem_Icc.mp hi; omega)
    rw [← value_pow, pow_succ (2 : ℕ) v, Nat.mul_assoc]

theorem recurrence_unique {q : ℕ} {b c : Vec} (hb : recurrence q b) (hc : recurrence q c) : b = c := by
  funext x
  induction x using Nat.strong_induction_on
  rename_i x ih
  by_cases hx : x = 0
  · simp [hx, hb.1, hc.1]
  obtain ⟨m, d, ⟨l, hd⟩, hxm⟩ := Nat.exists_eq_two_pow_mul_odd hx
  obtain ⟨n, y, ⟨k, hy⟩, hln⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero l)
  have hrun : 2 ^ (n + 1) * (2 * k + 1) - 1 = d := by rw [pow_succ', Nat.mul_assoc, ← hy, ← hln]; omega
  rw [hxm, ← hrun, hb.2, hc.2]
  apply sum_congr rfl
  intro i hi
  have hip : 2 ^ i ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (mem_Icc.mp hi).2
  have hypos : 0 < 2 ^ n := pow_pos (by decide) n
  have hkl : 2 * k + 1 ≤ l.succ := by rw [hln, hy]; exact Nat.le_mul_of_pos_left _ hypos
  have hlt : 2 * k < d := by omega
  have harg : 2 ^ i * k < x := calc
      2 ^ i * k ≤ 2 ^ (m + 1) * k := Nat.mul_le_mul_right _ hip
      _ = 2 ^ m * (2 * k) := by rw [pow_succ, Nat.mul_assoc]
      _ < x := by rw [hxm]; exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)
  rw [ih _ harg]

theorem sum_pairs (f : Vec) (h : ℕ) :
    ∑ i ∈ range (2 * h), f i = ∑ k ∈ range h, (f (2 * k) + f (2 * k + 1)) := by
  induction h
  · simp
  · rename_i h ih
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    abel

theorem sum_vector (q : ℤ) (n j : ℕ) :
    ∑ k ∈ range (2 ^ n), vector q k j = ((step (1 - q))^[n] (start q)) j := by
  induction n generalizing j
  · simp [vector]
  · rename_i n ih
    rw [pow_succ', sum_pairs, Function.iterate_succ_apply']
    simp_rw [vector_even, vector_odd, step, right]
    simp only [sum_add_distrib, ← mul_sum, ih]
    ring

theorem sumSeries (q : ℕ) (b : Vec) (hb : recurrence q b) :
    partialEGF b = egf (fun n => moment (1 - (q : ℤ)) n (start q)) := by
  rw [recurrence_unique hb (value_rec q)]
  ext n
  cases n
  · simp [partialEGF, egf, moment, start]
  · rename_i n
    simp [partialEGF, egf, value, sum_vector, moment, Function.iterate_succ_apply', step]

/-! ## Translation to formal power series -/

abbrev PS := PowerSeries ℚ
abbrev D := PowerSeries.derivative ℚ

def flowSeq (a : ℤ) : Vec
  | 0 => 0
  | n + 1 => a ^ n

def flow (a : ℤ) : PS := egf (flowSeq a)
def line (a : ℤ) (g : PS) : PS := 1 + C (a : ℚ) * g

@[simp] theorem coeff_egf (u : Vec) (n : ℕ) : coeff n (egf u) = (u n : ℚ)/n.factorial := coeff_mk ..

theorem derivative_egf (u : Vec) : D (egf u) = egf (fun j => u (j + 1)) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf]
  simp [Nat.factorial_succ]; field_simp

theorem egf_step (a : ℤ) (u : Vec) : egf (step a u) = line a X * D (egf u) := by
  rw [derivative_egf, line, add_mul, one_mul, mul_assoc]
  ext n
  cases n
  · simp [egf, step]
  · rename_i n
    rw [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_egf, coeff_egf, coeff_egf]
    simp [step, Nat.factorial_succ]; field_simp

@[simp] theorem flow_zero (a : ℤ) : constantCoeff (flow a) = 0 := by
  simp [flow, egf, flowSeq]

theorem flow_deriv (a : ℤ) : D (flow a) = line a (flow a) := by
  unfold flow
  rw [derivative_egf, line]
  ext n
  cases n
  · simp [egf, flowSeq]
  · rename_i n
    rw [map_add, coeff_C_mul, coeff_egf, coeff_egf]
    simp [flowSeq, pow_succ, mul_div_assoc, mul_comm]

theorem subst_line (a : ℤ) {g : PS} (hg : HasSubst g) :
    (line a X).subst g = line a g := by
  rw [line, subst_add hg, subst_mul hg, subst_X hg, subst_C]
  rw [← coe_substAlgHom hg, map_one]
  rfl

theorem subst_constant (f g : PS) (hg : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero hg
  change MvPowerSeries.constantCoeff (f.subst g) = _
  rw [constantCoeff_subst hs]
  simp only [map_pow]
  change (∑ᶠ i : ℕ, coeff i f • (constantCoeff g) ^ i) = _
  simp [hg, zero_pow_eq]
  rw [finsum_eq_single _ 0 (by intro i hi; simp [hi])]
  simp

theorem transfer_step (a : ℤ) (u : Vec) :
    D ((egf u).subst (flow a)) = (egf (step a u)).subst (flow a) := by
  have hs : HasSubst (flow a) := HasSubst.of_constantCoeff_zero (flow_zero a)
  rw [derivative_subst hs, egf_step, subst_mul hs, subst_line a hs, flow_deriv, mul_comm]

theorem transfer (a : ℤ) (u : Vec) :
    egf (fun n => moment a n u) = (egf u).subst (flow a) := by
  have it (n : ℕ) (v : Vec) : D^[n] ((egf v).subst (flow a)) = (egf ((step a)^[n] v)).subst (flow a) := by
    induction n generalizing v <;> simp_all [Function.iterate_succ_apply, transfer_step]
  ext n
  have h := constantCoeff_iterate_derivative ((egf u).subst (flow a)) n
  rw [it, subst_constant _ _ (flow_zero a)] at h
  simp [egf] at h
  rw [coeff_egf, div_eq_iff (by positivity : (n.factorial : ℚ) ≠ 0)]
  simpa [moment, egf, mul_comm] using h

theorem flow_pair (a : ℤ) : flow (-a) * line a (flow a) = flow a := by
  apply PowerSeries.derivative.ext
  · simp [Derivation.leibniz, line, flow_deriv]; ring
  · simp [line]

def factorials (n : ℕ) : ℤ := n.factorial

theorem geometric : (1 - X) * egf factorials = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n
  · simp [egf, factorials]
  · rename_i n
    rw [map_sub, coeff_succ_X_mul]
    simp [factorials, Nat.factorial_ne_zero]

theorem exponent_deriv (q : ℕ) : D (exponent q) = (egf factorials).subst (flow ((q : ℤ) - 1)) := by
  rw [← transfer]
  ext n
  rw [coeff_derivative, coeff_egf, moment_formula]
  simp [exponent, rowS, factorials, Nat.factorial_succ]
  field_simp
  apply sum_congr rfl
  intro i hi
  ring

theorem exponent_factor (q : ℕ) :
    (1 - flow ((q : ℤ) - 1)) * D (exponent q) = 1 := by
  rw [exponent_deriv]
  let g := flow ((q : ℤ) - 1)
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero (flow_zero _)
  have h := congrArg (fun v : PS => v.subst g) geometric
  change ((1 - X) * egf factorials).subst g = (1 : PS).subst g at h
  rw [subst_mul hs, subst_sub hs, subst_X hs, ← coe_substAlgHom hs, map_one] at h
  simpa only [coe_substAlgHom, g] using h

theorem ode_unique {f g c : PS} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hf' : D f = f * c) (hg' : D g = g * c) : f = g := by
  have hg0 : constantCoeff g ≠ 0 := hg ▸ one_ne_zero
  have hginv := PowerSeries.inv_mul_cancel g hg0
  have hprod : f * g⁻¹ = 1 := by
    apply PowerSeries.derivative.ext
    · simp [Derivation.leibniz, hf', hg', smul_eq_mul]
      linear_combination - (f * c * g⁻¹) * hginv
    · simp [hf, hg]
  calc
    f = (f * g⁻¹) * g := by rw [mul_assoc, hginv, mul_one]
    _ = g := by rw [hprod, one_mul]

theorem factor_lines (a : ℤ) :
    line (-(a + 1)) (flow (-a)) = line (-a) (flow (-a)) * (1 - flow a) := by
  have h := flow_pair a
  simp only [line, Int.cast_neg, Int.cast_add, Int.cast_one, map_neg, map_add, map_one] at h ⊢
  linear_combination - h

theorem opposite_lines (a : ℤ) :
    line (-a) (flow (-a)) * line a (flow a) = 1 := by
  have h := flow_pair a
  simp only [line, Int.cast_neg, map_neg] at h ⊢
  linear_combination - (C (a : ℚ)) * h

theorem exp_line : line 1 (flow 1) = exp ℚ := by
  apply exp_unique_of_derivative_eq_self
  · simp [line, flow_deriv]
  · simp [line]

/-! ## The two generating function identities -/

def answer (q : ℤ) : PS := (egf (start q)).subst (flow (1 - q))

@[simp] theorem answer_zero (q : ℤ) : constantCoeff (answer q) = 1 := by
  rw [answer, subst_constant _ _ (flow_zero _)]
  simp [egf, start]

theorem answer_ode (q : ℤ) :
    D (answer q) * line (-q) (flow (1 - q)) = answer q * line (1 - q) (flow (1 - q)) := by
  have hf := egf_step (-q) (start q)
  rw [start_fixed] at hf
  let g := flow (1 - q)
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero (flow_zero _)
  have h := congrArg (fun v : PS => v.subst g) hf
  change (egf (start q)).subst g = (line (-q) X * D (egf (start q))).subst g at h
  rw [subst_mul hs, subst_line _ hs] at h
  change D ((egf (start q)).subst g) * line (-q) g = (egf (start q)).subst g * line (1 - q) g
  rw [derivative_subst hs, show D g = line (1 - q) g from flow_deriv _]
  linear_combination - (line (1 - q) g) * h

theorem answer_eq_exp (q : ℕ) : answer q = (exp ℚ).subst (exponent q) := by
  let r : ℤ := q - 1
  have hneg : 1 - (q : ℤ) = -r := by dsimp [r]; ring
  have hsum : -(q : ℤ) = -(r + 1) := by dsimp [r]; ring
  let A := answer (q : ℤ)
  have hA := answer_ode (q : ℤ)
  rw [hsum, hneg, factor_lines] at hA
  have hunit : line (-r) (flow (-r)) ≠ 0 := by
    intro hz
    have h := congrArg (fun f : PS => constantCoeff f) hz
    simp [line] at h
  have hc : D A * (1 - flow r) = A := by
    apply mul_right_cancel₀ hunit
    unfold A
    linear_combination hA
  have hE := exponent_factor q
  change (1 - flow r) * D (exponent q) = 1 at hE
  have h0 : constantCoeff (exponent q) = 0 := by rfl
  have hs : HasSubst (exponent q) := HasSubst.of_constantCoeff_zero h0
  apply ode_unique (c := D (exponent q)) (answer_zero _)
  · rw [subst_constant _ _ h0, constantCoeff_exp]
  · change D A = A * D (exponent q)
    linear_combination D (exponent q) * hc - D A * hE
  · rw [derivative_subst hs, derivative_exp]

theorem answer_square : answer 2 ^ 2 * (2 - exp ℚ) = exp ℚ := by
  let A := answer 2
  have hd : D A * line (-2) (flow (-1)) = A * line (-1) (flow (-1)) := answer_ode 2
  have htwo : C (2 : ℚ) = (2 : PS) := map_ofNat C 2
  have d2 : D 2 = 0 := by rw [← htwo]; simp
  have hp : A ^ 2 * line (-2) (flow (-1)) = 1 := by
    apply PowerSeries.derivative.ext
    · simp [line, Derivation.leibniz, flow_deriv, htwo, d2] at hd ⊢
      linear_combination 2 * A * hd
    · simp [A, line]
  have he := opposite_lines 1
  rw [exp_line] at he
  have ht : line (-2) (flow (-1)) * exp ℚ = 2 - exp ℚ := by
    norm_num [line, htwo] at he ⊢
    linear_combination 2 * he
  change A ^ 2 * (2 - exp ℚ) = exp ℚ
  rw [← ht, ← mul_assoc, hp, one_mul]

theorem sums_as_answer (q : ℕ) (b : Vec) (hb : recurrence q b) :
    partialEGF b = answer q := by
  exact (sumSeries q b hb).trans (transfer _ _)

theorem square_all (b : Vec) (hb : recurrence 2 b) :
    partialEGF b ^ 2 * (2 - exp ℚ) = exp ℚ := by
  rw [sums_as_answer 2 b hb]; exact answer_square

end DyadicStirling

open DyadicStirling

/-- The complete proposition posed for MathOverflow 474865. -/
theorem OMA.solution : type_of% @OMA.S_mo_474865.main :=
  ⟨square_all, fun q _ => ⟨⟨value q, value_rec q⟩,
    fun b hb => (sums_as_answer q b hb).trans (answer_eq_exp q)⟩⟩

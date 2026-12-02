import OMAStatements.S_mo_185749

/-!
# Counting clusters in the composition graph of Boolean functions

Source: https://mathoverflow.net/questions/185749
Credit: @jarik1999
-/

open Finset
open scoped BigOperators Classical
noncomputable section
namespace OMA.S_mo_185749

variable {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

def histogram (T : X → R) : R →₀ ℕ := ∑ x, Finsupp.single (T x) 1

def column {a : ℕ} (T : X → Row X a) (i : Fin a) (x : X) : X := T x i

/-! ## Multiplicity of a joint truth-table histogram -/

omit [DecidableEq X] [Fintype R] in
private theorem hist_apply (T : X → R) (r : R) :
    histogram T r = (univ.filter fun x => T x = r).card := by
  simp [histogram, Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [DecidableEq X] in
private theorem hist_mem (T : X → R) :
    histogram T ∈ (univ : Finset R).finsuppAntidiag (Fintype.card X) := by
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  simpa only [hist_apply, Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset X)) (t := (univ : Finset R))
      (f := T) (fun _ _ => Finset.mem_univ _)).symm

omit [DecidableEq R] in
private theorem table_polynomial :
    (∑ r : R, MvPolynomial.X r : MvPolynomial R ℕ) ^ Fintype.card X =
      ∑ T : X → R, MvPolynomial.monomial (histogram T) 1 := by
  calc
    _ = ∏ _ : X, (∑ r : R, MvPolynomial.X r : MvPolynomial R ℕ) := by simp
    _ = ∑ T : X → R, ∏ x : X, (MvPolynomial.X (T x) : MvPolynomial R ℕ) := Fintype.prod_sum _
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro T _
  simpa [histogram, MvPolynomial.X] using
    (MvPolynomial.monomial_sum_prod (R := ℕ) (univ : Finset X)
      (fun x => Finsupp.single (T x) 1) (fun _ => 1)).symm

private theorem hist_fiber (d : R →₀ ℕ)
    (hd : d ∈ (univ : Finset R).finsuppAntidiag (Fintype.card X)) :
    (univ.filter fun T : X → R => histogram T = d).card = d.multinomial := by
  have hc := congrArg (MvPolynomial.coeff d) (table_polynomial (X := X) (R := R))
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype, if_pos (Finset.mem_finsuppAntidiag'.mp hd).1] at hc
  simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, eq_comm] using hc.symm

private theorem weighted_tables (w : (R →₀ ℕ) → ℕ) :
    (∑ T : X → R, w (histogram T)) =
      ∑ d ∈ (univ : Finset R).finsuppAntidiag (Fintype.card X), d.multinomial * w d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := histogram)
    (t := (univ : Finset R).finsuppAntidiag (Fintype.card X)) (fun T _ => hist_mem T)]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.sum_congr rfl (fun T hT => congrArg w (Finset.mem_filter.mp hT).2),
    Finset.sum_const, smul_eq_mul, hist_fiber (X := X) d hd]

/-! ## Edges determined by a histogram -/

private def vertices {a : ℕ} (T : X → Row X a) : Finset (X → X) :=
  univ.image (column T)

omit [DecidableEq X] [Fintype R] in
private theorem support_hist (T : X → R) :
    (histogram T).support = univ.image T := by
  ext r
  simp [Finsupp.mem_support_iff, hist_apply]

private theorem sep_iff {a : ℕ} (T : X → Row X a) :
    separated (histogram T) ↔ Function.Injective (column T) := by
  simp only [separated, support_hist, Finset.forall_mem_image, Finset.mem_univ, true_implies,
    Function.Injective, funext_iff, column]

private theorem inside_eq {a : ℕ} (T : X → Row X a) (h : X → X)
    (hi : Function.Injective (column T)) :
    ((vertices T) ∩ fromSet h (vertices T)).card = inside (histogram T) h := by
  let js := (univ : Finset (Fin a)).filter fun j => ∃ i : Fin a, h ∘ column T j = column T i
  have eqs : vertices T ∩ fromSet h (vertices T) = js.image (column T) := by
    ext g
    simp only [vertices, fromSet, js, Finset.mem_inter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  rw [eqs, Finset.card_image_of_injective _ hi]
  simp only [inside, support_hist, Finset.forall_mem_image, Finset.mem_univ, true_implies]
  congr 1
  simp only [js, funext_iff, Function.comp_apply, column]

private theorem composition_fiber {a : ℕ} (T : X → Row X a) (h : X → X) (i : Fin a) :
    (univ.filter fun g : X → X => h ∘ g = column T i).card =
      ∏ r : Row X a, (univ.filter fun y : X => h y = r i).card ^ histogram T r := by
  let p (r : Row X a) := univ.filter fun y : X => h y = r i
  have hf : (univ.filter fun g : X → X => h ∘ g = column T i) =
      Fintype.piFinset (fun x => p (T x)) := by
    ext g
    simp [p, funext_iff, column, Fintype.mem_piFinset]
  rw [hf, Fintype.card_piFinset]
  simpa only [Finset.prod_const, hist_apply, p] using
    (Finset.prod_fiberwise' (univ : Finset X) T (fun r => (p r).card)).symm

private theorem outgoing_eq {a : ℕ} (T : X → Row X a) (h : X → X)
    (hi : Function.Injective (column T)) :
    (fromSet h (vertices T)).card = outgoing (histogram T) h := by
  rw [fromSet, ← Finset.sum_card_fiberwise_eq_card_filter
    (univ : Finset (X → X)) (vertices T) (fun g => h ∘ g)]
  rw [vertices, Finset.sum_image (fun i _ j _ hij => hi hij)]
  exact Finset.sum_congr rfl fun i _ => composition_fiber T h i

private theorem good_iff {a : ℕ} (T : X → Row X a) (H : Finset (X → X)) (b : ℝ) :
    good H b (histogram T) ↔
      vertices T ∈ ((univ : Finset (X → X)).powersetCard a |>.filter
        fun S => b ≤ (internal H S : ℝ) / incident H S) := by
  have hc : (vertices T).card = a ↔ Function.Injective (column T) := by
    simpa [vertices, Set.injOn_univ] using
      (Finset.card_image_iff (s := (univ : Finset (Fin a))) (f := column T))
  simp only [good, sep_iff, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, hc]
  apply and_congr_right
  intro hi
  have hJ : internal H (vertices T) = histInternal H (histogram T) :=
    Finset.sum_congr rfl fun h _ => inside_eq T h hi
  have hL : incident H (vertices T) = histIncident H (histogram T) := by
    apply Finset.sum_congr rfl
    intro h _
    have hu := Finset.card_union_add_card_inter (vertices T) (fromSet h (vertices T))
    rw [inside_eq T h hi, outgoing_eq T h hi, hc.mpr hi] at hu
    omega
  rw [hJ, hL]

/-! ## Removing the ordering of the columns -/

private theorem table_orders {a : ℕ} (S : Finset (X → X)) (hs : S.card = a) :
    (univ.filter fun T : X → Row X a => vertices T = S).card = a.factorial := by
  let make (f : Fin a ≃ ↥S) (x : X) (i : Fin a) := (f i).val x
  have hm (f : Fin a ≃ ↥S) : vertices (make f) = S := by
    ext g
    simp only [vertices, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (f i).property
    · intro hg
      exact ⟨f.symm ⟨g, hg⟩, congrArg Subtype.val (f.apply_symm_apply ⟨g, hg⟩)⟩
  have hi : Function.Injective make := by
    intro f g hfg
    exact Equiv.ext fun i => Subtype.ext (funext fun x => congrFun (congrFun hfg x) i)
  have hsurr (T : X → Row X a) (ht : vertices T = S) : ∃ f, make f = T := by
    have hm' (i : Fin a) : column T i ∈ S :=
      ht ▸ Finset.mem_image_of_mem (column T) (Finset.mem_univ i)
    let c (i : Fin a) : ↥S := ⟨column T i, hm' i⟩
    have hsur : Function.Surjective c := by
      intro g
      have hg : g.val ∈ vertices T := ht ▸ g.property
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hg
      exact ⟨i, Subtype.ext he⟩
    have hb : Function.Bijective c :=
      (Fintype.bijective_iff_surjective_and_card c).2 ⟨hsur, by simp [hs]⟩
    exact ⟨Equiv.ofBijective c hb, rfl⟩
  have heq : (univ.filter fun T : X → Row X a => vertices T = S) = univ.image make := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨hsurr T, fun ⟨f, hf⟩ => hf ▸ hm f⟩
  rw [heq, Finset.card_image_of_injective _ hi, Finset.card_univ]
  simpa using (Fintype.card_equiv (Fintype.equivOfCardEq (α := Fin a) (β := ↥S) (by simp [hs])))

private theorem ordered_clusters (H : Finset (X → X)) (a : ℕ) (b : ℝ) :
    a.factorial * countClusters H a b =
      ∑ T : X → Row X a, (if good H b (histogram T) then 1 else 0 : ℕ) := by
  let sets := ((univ : Finset (X → X)).powersetCard a).filter fun S =>
    b ≤ (internal H S : ℝ) / incident H S
  calc
    _ = ∑ _S ∈ sets, a.factorial := by simp [countClusters, sets, Nat.mul_comm]
    _ = ∑ S ∈ sets, (univ.filter fun T : X → Row X a => vertices T = S).card := ?_
    _ = (univ.filter fun T : X → Row X a => vertices T ∈ sets).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ = _ := ?_
  · apply Finset.sum_congr rfl
    intro S hS
    exact (table_orders S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2).symm
  · simp [good_iff, sets]

/-- Double-counting identity for any finite family of composition labels. -/
theorem count_formula (H : Finset (X → X)) (a : ℕ) (b : ℝ) :
    a.factorial * countClusters H a b = histogramSum H a b := by
  rw [ordered_clusters, weighted_tables (X := X)
    (fun d : Row X a →₀ ℕ => if good H b d then 1 else 0)]
  simp [histogramSum, mul_ite]

end OMA.S_mo_185749

open OMA.S_mo_185749 in
theorem OMA.solution : type_of% @OMA.S_mo_185749.main := by
  intro n k a b
  rw [← count_formula, Nat.mul_div_cancel_left _ (Nat.factorial_pos a)]

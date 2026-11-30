import OMAStatements.S_oeis_a284049

-- Reduction of OEIS A284049. Credit: @jarik1999, with OpenAI Codex.
namespace OMA.R_oeis_a284049_R1
open OMA.S_oeis_a284049

/-- The additive number theory input. Its proof on paper counts signed prime triples. -/
def H1 : Prop :=
  ∀ b C : ℕ, 0 < b → ∃ T : ℕ, ∀ x ≥ T, Odd (x+b) →
    ∃ (K : ℕ) (V : Finset ℕ), K < V.card ∧
      ∀ v ∈ V, 0 < v ∧ v < x ∧ (v+x).Prime ∧
        ∃ u : ℕ, C ≤ u ∧ u ≤ K ∧ (b+u).Prime ∧ (u+v).Prime

/-- Two properties of the specified greedy recurrence, independent of prime distribution. -/
def H2 : Prop :=
  Function.Injective (fun n : ℕ => a (n+1)) ∧
  ∀ n b : ℕ, 0 < b → b ∉ Set.range (fun i : ℕ => a (i+1)) →
    (b+a (n+1)).Prime → a (n+2) < b

section

private lemma omitted_reflections {R : Set ℕ} {F : ℕ → ℕ}
    (hinj : Set.InjOn F R)
    (greedy : ∀ v ∈ R, ∀ b : ℕ, 0 < b → b ∉ R → (b+v).Prime → F v < b)
    {b : ℕ} (hb : 0 < b) (hmiss : b ∉ R) :
    ∃ C : ℕ, ∀ u ≥ C, (b+u).Prime → u ∉ R := by
  let T : Set ℕ := {u | u ∈ R ∧ (b+u).Prime}
  have hmap : F '' T ⊆ Set.Iio b := Set.image_subset_iff.mpr (fun u hu => greedy u hu.1 b hb hmiss hu.2)
  have hfin : T.Finite := ((Set.finite_Iio b).subset hmap).of_finite_image (hinj.mono (fun _ h => h.1))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  exact ⟨M+1, fun u hu hp hr => (Nat.not_succ_le_self M) (hu.trans (hM (show u ∈ T from ⟨hr, hp⟩)))⟩

private lemma omitted_middle {R : Set ℕ} {F : ℕ → ℕ}
    (hinj : Set.InjOn F R)
    (greedy : ∀ v ∈ R, ∀ b : ℕ, 0 < b → b ∉ R → (b+v).Prime → F v < b)
    {V : Finset ℕ} {K : ℕ} (large : K < V.card)
    (links : ∀ v ∈ V, ∃ u : ℕ, 0 < u ∧ u ≤ K ∧ u ∉ R ∧ (u+v).Prime) :
    ∃ v ∈ V, v ∉ R := by
  by_contra! hall
  have hsmall (v : ℕ) (hv : v ∈ V) : F v < K := (links v hv).elim (fun u h => (greedy v (hall v hv) u h.1 h.2.2.1 h.2.2.2).trans_le h.2.1)
  have hm : Set.MapsTo F (V : Set ℕ) (Finset.range K : Set ℕ) := fun v hv => Finset.mem_range.mpr (hsmall v hv)
  have hc := Finset.card_le_card_of_injOn F hm (hinj.mono (fun v hv => hall v hv))
  exact (Nat.not_le_of_gt large) (Finset.card_range K ▸ hc)

private lemma descent_for_origin {R : Set ℕ} {F : ℕ → ℕ}
    (hinj : Set.InjOn F R)
    (greedy : ∀ v ∈ R, ∀ b : ℕ, 0 < b → b ∉ R → (b+v).Prime → F v < b)
    (rich : H1) {b : ℕ} (hb : 0 < b) (hm : b ∉ R) :
    ∃ T : ℕ, ∀ x ≥ T, Odd (x+b) → x ∈ R → F x < x := by
  obtain ⟨C, hC⟩ := omitted_reflections hinj greedy hb hm
  obtain ⟨T, hT⟩ := rich b (C+1) hb
  refine ⟨T, ?_⟩
  intro x hx hodd hxR
  obtain ⟨K, V, hlarge, edge⟩ := hT x hx hodd
  have hlinks (v : ℕ) (hv : v ∈ V) : ∃ u : ℕ, 0 < u ∧ u ≤ K ∧ u ∉ R ∧ (u+v).Prime := (edge v hv).2.2.2.elim (fun u h => ⟨u, (Nat.zero_lt_succ C).trans_le h.1, h.2.1, hC u ((Nat.le_succ C).trans h.1) h.2.2.1, h.2.2.2⟩)
  obtain ⟨v, hv, hvR⟩ := omitted_middle hinj greedy hlarge hlinks
  exact (greedy x hxR v (edge v hv).1 hvR (edge v hv).2.2.1).trans (edge v hv).2.1

private lemma cover_of_ascent {R : Set ℕ} {F : ℕ → ℕ}
    (hinj : Set.InjOn F R)
    (greedy : ∀ v ∈ R, ∀ b : ℕ, 0 < b → b ∉ R → (b+v).Prime → F v < b)
    (ascent : ∀ T : ℕ, ∃ x ≥ T, x ∈ R ∧ x ≤ F x)
    (rich : H1) {b : ℕ} (hb : 0 < b) : b ∈ R := by
  by_contra hm
  obtain ⟨C, hC⟩ := omitted_reflections hinj greedy hb hm
  obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes (C+b+3)
  let c := p-b
  have hcC : C ≤ c := by dsimp [c]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have heq : b+c = p := Nat.add_sub_of_le (by omega)
  have hcMiss : c ∉ R := hC c hcC (heq ▸ hpPrime)
  have hpOdd : p % 2 = 1 := Nat.odd_iff.mp (hpPrime.odd_of_ne_two (by omega))
  obtain ⟨T, hT⟩ := descent_for_origin hinj greedy rich hb hm
  obtain ⟨U, hU⟩ := descent_for_origin hinj greedy rich hc hcMiss
  obtain ⟨x, hx, hxR, hRise⟩ := ascent (max T U)
  have hpar : Odd (x+b) ∨ Odd (x+c) := by simpa only [Nat.odd_iff] using (show (x+b)%2=1 ∨ (x+c)%2=1 by omega)
  exact hpar.elim (fun h => (not_lt_of_ge hRise) (hT x ((le_max_left T U).trans hx) h hxR)) (fun h => (not_lt_of_ge hRise) (hU x ((le_max_right T U).trans hx) h hxR))

private lemma late_ascent {f : ℕ → ℕ} (hf : Function.Injective f) (T : ℕ) :
    ∃ n, T ≤ f n ∧ f n ≤ f (n+1) := by
  classical
  have hfin : (f ⁻¹' Set.Iio T).Finite := (Set.finite_Iio T).preimage hf.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have htail {n : ℕ} (hn : M+1 ≤ n) : T ≤ f n := le_of_not_gt (fun h => (Nat.not_succ_le_self M) (hn.trans (hM h)))
  have hnon : ∃ k : ℕ, ∃ n : ℕ, M+1 ≤ n ∧ f n = k := ⟨f (M+1), M+1, le_rfl, rfl⟩
  obtain ⟨n, hn, hval⟩ := Nat.find_spec hnon
  have hle : Nat.find hnon ≤ f (n+1) := Nat.find_min' hnon ⟨n+1, hn.trans (Nat.le_succ n), rfl⟩
  exact ⟨n, htail hn, hval.trans_le hle⟩

private lemma cover_of_greedy {f : ℕ → ℕ} (hf : Function.Injective f)
    (next_lt : ∀ n b : ℕ, 0 < b → b ∉ Set.range f → (b+f n).Prime → f (n+1) < b)
    (rich : H1) {b : ℕ} (hb : 0 < b) : b ∈ Set.range f := by
  let F (v : ℕ) := f (Function.invFun f v + 1)
  have hnxt (n : ℕ) : F (f n) = f (n+1) := congrArg (fun k => f (k+1)) (Function.leftInverse_invFun hf n)
  have hr : Set.InjOn F (Set.range f) := fun x hx y hy h => (Function.invFun_eq hx).symm.trans ((congrArg f (Nat.add_right_cancel (hf h))).trans (Function.invFun_eq hy))
  have g : ∀ v ∈ Set.range f, ∀ t : ℕ, 0 < t → t ∉ Set.range f → (t+v).Prime → F v < t := fun v hv t ht hm hp => next_lt (Function.invFun f v) t ht hm ((congrArg (fun z : ℕ => (t+z).Prime) (Function.invFun_eq hv)).mpr hp)
  have ha (T : ℕ) : ∃ x ≥ T, x ∈ Set.range f ∧ x ≤ F x := (late_ascent hf T).elim (fun n h => ⟨f n, h.1, ⟨n, rfl⟩, h.2.trans_eq (hnxt n).symm⟩)
  exact cover_of_ascent hr g ha rich hb

private lemma pos_inj (h : Function.Injective (fun n : ℕ => a (n+1))) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (eqv : a n = a m) : n=m := by
  have e : a ((n-1)+1) = a ((m-1)+1) := by simpa only [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm] using eqv
  exact (Nat.sub_add_cancel hn).symm.trans ((congrArg (fun k : ℕ => k+1) (h e)).trans (Nat.sub_add_cancel hm))

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284049.main :=
  fun h1 h2 =>
    ⟨fun _ _ hn hm h => pos_inj h2.1 hn hm h,
      fun _ hk => (cover_of_greedy h2.1 h2.2 h1 hk).elim
        (fun n hn => ⟨n+1, Nat.zero_lt_succ n, hn⟩)⟩

end OMA.R_oeis_a284049_R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareQuotientRows
import all TiltedIsing.Impl.Transfer.WitnessEndpointBareSignedBBF
import Mathlib.Tactic

/-! # Initial sampled site rows of the physical insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed first-integration coefficients grouped by their ordered
site words, with the empty word removed (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointSampledInitialRows
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra n)
    (i : FiniteVolumeBBFSiteWordIndex (torusFirstStepModePeriodLattice T) d) : ℂ :=
  if Even (i.1.val + 2) then
    ∑ a : WitnessBareSiteWords n, if witnessBareSiteWord out a = finiteVolumeBBFSiteWord i then
      witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) out Y a else 0
  else 0

private theorem bareSiteWord_matches_index_unique
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} {i j : FiniteVolumeBBFSiteWordIndex Γ d}
    (hi : Even (i.1.val + 2)) (hj : Even (j.1.val + 2))
    (h : finiteVolumeBBFSiteWord i = finiteVolumeBBFSiteWord j) : i = j := by
  obtain ⟨k, i⟩ := i
  obtain ⟨l, j⟩ := j
  have h₀ := congrArg List.length h
  simp only [finiteVolumeBBFSiteWord, ite_eq_left hi, ite_eq_left hj, List.length_ofFn] at h₀
  have hkl : k = l := Fin.ext (by omega)
  subst l
  simp only [finiteVolumeBBFSiteWord, ite_eq_left hi, List.ofFn_inj] at h
  exact congrArg (Sigma.mk k) ((finiteVolumeBBFSiteWordCoordinates Γ k).injective h)

set_option backward.isDefEq.respectTransparency false in
/-- The initial sampled rows reconstruct the scalar-free physical grid
insertion. The index range covers every positive-degree spatial word
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledInitialRows_readout
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (hd : n ≤ d) :
    let Γ := torusFirstStepModePeriodLattice T
    let rW := Real.sqrt cut.cutoff.d.1
    let rB := 1 / rW
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let field (x : JetLeg × Q[Γ]) := ExteriorAlgebra.ι ℂ
      (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2)
    ∑ i : FiniteVolumeBBFSiteWordIndex Γ d,
        witnessEndpointSampledInitialRows y cut out Y i • ((finiteVolumeBBFSiteWord i).map field).prod =
      ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) Y -
        (monomialBasis n).coord ∅ Y • 1 := by
  intro Γ rW rB τ field
  let word := witnessBareSiteWord out
  let coeff := witnessBareSiteCoefficient y rB rW out Y
  let node (z : List (JetLeg × Q[Γ])) := (z.map field).prod
  have hYEven := witnessEndpoint_even_of_colourBalanced out Y hY
  rw [witnessBareSiteWords_readout y rB rW out grid p Y hYEven, eq_sub_iff_add_eq]
  change (∑ i : FiniteVolumeBBFSiteWordIndex Γ d,
    witnessEndpointSampledInitialRows y cut out Y i • node (finiteVolumeBBFSiteWord i)) +
    (monomialBasis n).coord ∅ Y • 1 = ∑ a, coeff a • node (word a)
  have hsplit (i : FiniteVolumeBBFSiteWordIndex Γ d) :
      witnessEndpointSampledInitialRows y cut out Y i • node (finiteVolumeBBFSiteWord i) =
        ∑ a : WitnessBareSiteWords n,
          if Even (i.1.val + 2) ∧ word a = finiteVolumeBBFSiteWord i then
            coeff a • node (word a) else 0 := by
    unfold witnessEndpointSampledInitialRows
    by_cases he : Even (i.1.val + 2)
    · rw [ite_eq_left he, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [he, true_and]
      split_ifs with h
      · change coeff a • node (finiteVolumeBBFSiteWord i) = coeff a • node (witnessBareSiteWord out a)
        rw [h]
      · exact zero_smul _ _
    · simp [he]
  have hscalar : (monomialBasis n).coord ∅ Y • (1 : Algebra d) =
      ∑ a : WitnessBareSiteWords n, if a.1 = ∅ then coeff a • node (word a) else 0 := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single (∅ : Finset (Fin (2 * n)))]
    · letI : Unique (Fin (∅ : Finset (Fin (2 * n))).card → Fin 2) :=
        ⟨⟨fun i => Fin.elim0 (Fin.cast Finset.card_empty i)⟩, fun _ => funext
          fun i => Fin.elim0 (Fin.cast Finset.card_empty i)⟩
      simp only [ite_true, Fintype.sum_unique]
      simp [coeff, node, word, witnessBareSiteWord, witnessBareSiteCoefficient]
    · intro b _ hb
      simp [hb]
    · simp
  simp_rw [hsplit]
  rw [Finset.sum_comm, hscalar, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.1 = ∅
  · have hw : word a = [] := by
      unfold word witnessBareSiteWord
      simp [ha]
    have hn (i : FiniteVolumeBBFSiteWordIndex Γ d) :
        ¬ (Even (i.1.val + 2) ∧ word a = finiteVolumeBBFSiteWord i) := by
      rintro ⟨he, h⟩
      have hl := congrArg List.length h
      simp [hw, finiteVolumeBBFSiteWord, he] at hl
    simp [ha, hn]
  · rw [ite_eq_right ha, add_zero]
    by_cases he : Even a.1.card
    · have hp : 2 ≤ a.1.card := by
        have hm := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
        obtain ⟨v, hv⟩ := he
        omega
      have hcard : a.1.card ≤ 2 * n := by simpa using Finset.card_le_univ a.1
      let k : Fin (2 * d) := ⟨a.1.card - 2, by omega⟩
      have hk : k.val + 2 = a.1.card := by dsimp [k]; omega
      let z (j : Fin a.1.card) : JetLeg × Q[Γ] :=
        let u := a.1.orderEmbOfFin rfl j
        ((if (out u).2 then jetBlackLabel (a.2 j) else jetWhiteLabel (a.2 j),
          JetMultiIndex.zero), -torusFirstStepModeQuotientEquiv T (out u).1)
      let i : FiniteVolumeBBFSiteWordIndex Γ d :=
        ⟨k, (finiteVolumeBBFSiteWordCoordinates Γ k).symm (z ∘ finCongr hk)⟩
      have hi : Even (i.1.val + 2) := hk.symm ▸ he
      have hw : word a = finiteVolumeBBFSiteWord i := by
        unfold word witnessBareSiteWord finiteVolumeBBFSiteWord
        rw [ite_eq_left he, ite_eq_left hi]
        change List.ofFn z = List.ofFn (finiteVolumeBBFSiteWordCoordinates Γ k i.2)
        change List.ofFn z = List.ofFn (finiteVolumeBBFSiteWordCoordinates Γ k
          ((finiteVolumeBBFSiteWordCoordinates Γ k).symm (z ∘ finCongr hk)))
        rw [Equiv.apply_symm_apply]
        exact List.ofFn_congr hk.symm z
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left ⟨hi, hw⟩]
      · intro j _ hj
        apply ite_eq_right
        rintro ⟨hjEven, hjWord⟩
        exact hj (bareSiteWord_matches_index_unique Γ hjEven hi (hjWord.symm.trans hw))
      · simp
    · have hc : coeff a = 0 := by
        unfold coeff witnessBareSiteCoefficient
        have hz : (monomialBasis n).coord a.1 Y = 0 := hYEven _ he
        dsimp only
        rw [hz, zero_mul]
      simp [hc]

set_option backward.isDefEq.respectTransparency false in
/-- Nonzero initial rows have zero colour charge and carry only
undifferentiated site fields (Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledInitialRows_support
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (i : FiniteVolumeBBFSiteWordIndex (torusFirstStepModePeriodLattice T) d)
    (hi : witnessEndpointSampledInitialRows y cut out Y i ≠ 0) :
    witnessEndpointSiteWordColourCharge (torusFirstStepModePeriodLattice T) i = 0 ∧
      ∀ j, (finiteVolumeBBFSiteWordCoordinates
        (torusFirstStepModePeriodLattice T) i.1 i.2 j).1.2 = JetMultiIndex.zero := by
  let Γ := torusFirstStepModePeriodLattice T
  have he : Even (i.1.val + 2) := by
    by_contra hn
    exact hi (ite_eq_right hn)
  let term (a : WitnessBareSiteWords n) :=
    if witnessBareSiteWord out a = finiteVolumeBBFSiteWord i then
      witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) out Y a
    else 0
  have hterm : ∃ a, term a ≠ 0 := by
    by_contra! hz
    apply hi
    rw [witnessEndpointSampledInitialRows, ite_eq_left he]
    exact Finset.sum_eq_zero fun a _ => hz a
  obtain ⟨a, ha⟩ := hterm
  have hw : witnessBareSiteWord out a = finiteVolumeBBFSiteWord i := by
    by_contra hn
    exact ha (ite_eq_right hn)
  have hnonzero : (monomialBasis n).coord a.1 Y ≠ 0 := by
    intro hz
    apply ha
    simp only [term, hw, ite_true, witnessBareSiteCoefficient, hz, zero_mul]
  have hbal := hY a.1 hnonzero
  have hEven := witnessEndpoint_even_of_colourBalanced out Y hY
  have hea : Even a.1.card := by
    by_contra hn
    exact hnonzero (hEven a.1 hn)
  let e := a.1.orderEmbOfFin rfl
  let z (j : Fin a.1.card) : JetLeg × Q[Γ] :=
    ((if (out (e j)).2 then jetBlackLabel (a.2 j) else jetWhiteLabel (a.2 j),
      JetMultiIndex.zero), -torusFirstStepModeQuotientEquiv T (out (e j)).1)
  let coord := finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
  have hlist : List.ofFn z = List.ofFn coord := by
    rw [witnessBareSiteWord, ite_eq_left hea, finiteVolumeBBFSiteWord, ite_eq_left he] at hw
    exact hw
  have hlen : i.1.val + 2 = a.1.card := by
    simpa only [List.length_ofFn] using (congrArg List.length hlist).symm
  have hcoord : coord = z ∘ finCongr hlen :=
    List.ofFn_inj.mp (hlist.symm.trans (List.ofFn_congr hlen.symm z))
  refine ⟨?_, fun j => by change (coord j).1.2 = _; rw [hcoord]; rfl⟩
  unfold witnessEndpointSiteWordColourCharge
  change (∑ j, if (coord j).1.1.val % 2 = 0 then (1 : ℤ) else -1) = 0
  rw [hcoord]
  let charge (u : Fin (2 * n)) : ℤ := if (out u).2 then 1 else -1
  have hz (j : Fin a.1.card) :
      (if (z j).1.1.val % 2 = 0 then (1 : ℤ) else -1) = charge (e j) := by
    cases hb : (out (e j)).2 <;> simp [z, charge, hb, jetBlackLabel, jetWhiteLabel]
  simp only [Function.comp_apply, hz]
  rw [Equiv.sum_comp (finCongr hlen) (fun j => charge (e j))]
  change (∑ j, charge ((a.1.orderIsoOfFin rfl j).val)) = 0
  calc
    _ = ∑ u ∈ a.1, charge u := by
      exact (Equiv.sum_comp (a.1.orderIsoOfFin rfl).toEquiv (fun u => charge u.val)).trans
        (Finset.sum_attach a.1 charge)
    _ = 0 := ?_
  unfold charge
  simp only [Finset.sum_ite, Finset.sum_const]
  have hf : a.1.filter (fun u => ¬ (out u).2 = true) =
      a.1.filter (fun u => (out u).2 = false) := by
    ext u
    cases (out u).2 <;> simp
  rw [hf, hbal, smul_neg, add_neg_cancel]

private theorem sampledInitial_anchorWeight_le
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (z : Fin m → Q[Γ]) (j : Fin m)
    (anchor : Q[Γ]) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor z) ≤
      finiteVolumeJetBBFPositionWeight Γ κ s z *
        finiteVolumeJetBBFLineWeight Γ κ s (anchor - z j) := by
  letI := finiteVolumeJetPseudoMetric Γ
  have hsubset : Set.range (Fin.cons anchor z) ⊆ Set.range z ∪ {anchor, z j} := by
    rw [Fin.range_cons]
    intro x hx
    rcases hx with (rfl | hx)
    · exact Or.inr (by simp)
    · exact Or.inl hx
  have hdiam : Metric.diam (Set.range (Fin.cons anchor z)) ≤
      Metric.diam (Set.range z) + dist anchor (z j) := by
    refine (Metric.diam_mono hsubset ((Set.finite_range z).union (by simp)).isBounded).trans ?_
    rw [← Metric.diam_pair]
    exact Metric.diam_union' ⟨z j, ⟨j, rfl⟩, by simp⟩
  unfold finiteVolumeJetBBFPositionWeight finiteVolumeJetBBFLineWeight
  rw [finiteVolumeJetDiameter_eq_diam Γ, finiteVolumeJetDiameter_eq_diam Γ, ← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  have hd : dist anchor (z j) = finiteVolumeJetDistance Γ (anchor - z j) := rfl
  rw [← hd]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam hs)).trans ?_
  let a := s * Metric.diam (Set.range z)
  let b := s * dist anchor (z j)
  rw [mul_add]
  change Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b
  nlinarith [Real.sq_sqrt (show 0 ≤ a from mul_nonneg hs Metric.diam_nonneg),
    Real.sq_sqrt (show 0 ≤ b from mul_nonneg hs dist_nonneg),
    Real.sq_sqrt (show 0 ≤ a + b from add_nonneg (mul_nonneg hs Metric.diam_nonneg)
      (mul_nonneg hs dist_nonneg)), Real.sqrt_nonneg (a + b),
    Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

set_option backward.isDefEq.respectTransparency false in
/-- The same signed incoming insertion rows obey the sampled anchored
diameter budget in matching-scale field units (Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledInitialRows_mass_le
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * n) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (ha : 2 * κ * Real.sqrt s ≤ a) (hc : 2 * (ρ * Real.sqrt s) ≤ c) :
    let Γ := torusFirstStepModePeriodLattice T
    let anchor := ((-torusFirstStepModeCoordinates r : HexCoord) : Q[Γ])
    let coord (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
    (∑ i : FiniteVolumeBBFSiteWordIndex Γ d,
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (i.1.val + 2) (coord i) *
        ‖witnessEndpointSampledInitialRows y cut out Y i‖) ≤
      (s ^ 2)⁻¹ * singleInsertionNorm out a c x Y := by
  intro Γ anchor coord
  let b := ρ * Real.sqrt s
  have hb : 0 ≤ b := mul_nonneg hρ (Real.sqrt_nonneg s)
  let coeff {m : ℕ} (z : Fin m → JetLeg × Q[Γ]) :=
    ∑ a : WitnessBareSiteWords n, if witnessBareSiteWord out a = List.ofFn z then
      witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) out Y a else 0
  let W {m : ℕ} (j : Fin m) (z : Fin m → JetLeg × Q[Γ]) :=
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun k => (z k).2) *
      finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z j).2)
  let B (l : Fin (2 * n)) :=
    b ^ (l.val + 1) * ∑ z : Fin (l.val + 1) → JetLeg × Q[Γ], W 0 z * ‖coeff z‖
  have hB (l : Fin (2 * n)) : 0 ≤ B l := by
    unfold B W finiteVolumeJetBBFPositionWeight finiteVolumeJetBBFLineWeight
    positivity
  have hbound := witnessEndpoint_bareQuotientRows_pivot_le_of_anchoredNorm
    y cut out grid p Y hY x r hr base hbase a c b κ 0 s hb hc hκ le_rfl hs
    (by simpa only [add_zero] using ha) (fun _ => 0)
  change ‖(monomialBasis n).coord ∅ Y‖ + ∑ l : Fin (2 * n), s ^ 2 * b ^ (l.val + 1) *
    (∑ z : Fin (l.val + 1) → JetLeg × Q[Γ], W 0 z * ‖coeff z‖) ≤ _ at hbound
  have htotal : (∑ l, B l) ≤ (s ^ 2)⁻¹ * singleInsertionNorm out a c x Y := by
    apply (le_inv_mul_iff₀ (pow_pos hs 2)).mpr
    rw [Finset.mul_sum]
    simpa only [B, mul_assoc] using
      (le_add_of_nonneg_left (norm_nonneg ((monomialBasis n).coord ∅ Y))).trans hbound
  let A (k : Fin (2 * d)) := ∑ v,
    witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (k.val + 2) (coord ⟨k, v⟩) *
      ‖witnessEndpointSampledInitialRows y cut out Y ⟨k, v⟩‖
  rw [Fintype.sum_sigma]
  change (∑ k, A k) ≤ _
  have hout (k : Fin (2 * d)) (hk : 2 * n < k.val + 2) : A k = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have hz : witnessEndpointSampledInitialRows y cut out Y ⟨k, v⟩ = 0 := by
      unfold witnessEndpointSampledInitialRows
      split_ifs with he
      · apply Finset.sum_eq_zero
        intro i _
        apply ite_eq_right
        intro hw
        have hlen := congrArg List.length hw
        simp only [finiteVolumeBBFSiteWord, ite_eq_left he, List.length_ofFn] at hlen
        unfold witnessBareSiteWord at hlen
        split_ifs at hlen with hi
        · have hc' : i.1.card ≤ 2 * n := by simpa using Finset.card_le_univ i.1
          simp only [List.length_ofFn] at hlen
          omega
      · rfl
    simp [hz]
  have hdegree (k : Fin (2 * d)) (hk : k.val + 2 ≤ 2 * n) :
      A k ≤ B ⟨k.val + 1, by omega⟩ := by
    let l : Fin (2 * n) := ⟨k.val + 1, by omega⟩
    change A k ≤ B l
    dsimp only [B]
    rw [Finset.mul_sum]
    let E := finiteVolumeBBFSiteWordCoordinates Γ k
    rw [← E.sum_comp (fun z : Fin (k.val + 2) → JetLeg × Q[Γ] =>
      b ^ (k.val + 2) * (W 0 z * ‖coeff z‖))]
    apply Finset.sum_le_sum
    intro v _
    let i : FiniteVolumeBBFSiteWordIndex Γ d := ⟨k, v⟩
    let z := coord i
    let m := witnessEndpointSampledInitialRows y cut out Y i
    change witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (k.val + 2) z * ‖m‖ ≤
      b ^ (k.val + 2) * (W 0 z * ‖coeff z‖)
    by_cases hm : m = 0
    · rw [hm, norm_zero, mul_zero]
      unfold W finiteVolumeJetBBFPositionWeight finiteVolumeJetBBFLineWeight
      positivity
    have he : Even (k.val + 2) := by
      by_contra hn
      exact hm (ite_eq_right hn)
    have hcoeff : m = coeff z := by
      simp only [m, witnessEndpointSampledInitialRows, ite_eq_left he, coeff, z, coord, i,
        finiteVolumeBBFSiteWord]
      rfl
    have hzero := (witnessEndpoint_sampledInitialRows_support y cut out Y hY i hm).2
    change ∀ j, (z j).1.2 = JetMultiIndex.zero at hzero
    unfold witnessEndpointSampledRetainedAnchorWeight
    simp only [hzero, JetMultiIndex.order, JetMultiIndex.zero, Pi.zero_apply, Finset.sum_const_zero, pow_zero,
      Finset.prod_const_one, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← hcoeff]
    rw [abs_of_nonneg (mul_nonneg hρ (Real.sqrt_nonneg s))]
    unfold W
    have h := sampledInitial_anchorWeight_le Γ (fun j => (z j).2) 0 anchor κ s hκ hs.le
    calc
      _ ≤ (s ^ 2)⁻¹ *
          (finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
            finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z 0).2)) * b ^ (k.val + 2) * ‖m‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg s))) (pow_nonneg hb _)) (norm_nonneg _)
      _ = _ := by ring
  refine le_trans ?_ htotal
  by_cases hn : n = 0
  · rw [Finset.sum_eq_zero (fun k _ => hout k (by omega))]
    exact Finset.sum_nonneg fun l _ => hB l
  rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 * d) => k.val + 2 ≤ 2 * n)]
  · refine Finset.sum_le_sum_of_injOn
      (fun k : Fin (2 * d) => if hk : k.val + 2 ≤ 2 * n then (⟨k.val + 1, by omega⟩ : Fin (2 * n))
        else ⟨k.val % (2 * n), Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_ ?_
    · intro k hk l hl heq
      have hk' := (Finset.mem_filter.mp hk).2
      have hl' := (Finset.mem_filter.mp hl).2
      simp only [dite_eq_left hk', dite_eq_left hl', Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    · intro _ _
      exact Finset.mem_univ _
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      simpa only [dite_eq_left hk'] using hdegree k hk'
    · intro l _ _
      exact hB l
  · intro k _ hk
    exact le_of_not_gt (fun h => hk (hout k h))

end TiltedIsing.Impl.Transfer

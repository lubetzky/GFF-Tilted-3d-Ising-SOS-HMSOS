-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionChildSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExhaustionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationLimits
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RemainderMarkedHasSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SineProductionColorSum

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAnchors
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainChildMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularCenterMajorant

/-! # Positive production limits from the predecessor envelopes -/

public section

open Classical Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Finite ordinary joined norm controls the unweighted complete coefficient
at every field pivot. This qualitative estimate uses the degree and jet
weights only at this fixed degree and fixed labels. -/
theorem item5_ordinaryPinnedCoefficient_summable_of_joinedNorm
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {n : ℕ} (hn : 2 ≤ n) (pivot : Fin n)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hK : wickJoinedNormAt K κ b s < ⊤) :
    Summable (fun z : {z : Fin n → JetLeg × Pt // (z pivot).2 = 0} =>
      ‖K.value n (Prod.fst ∘ z.val) (Prod.snd ∘ z.val)‖) := by
  let Z := {z : Fin n → JetLeg × Pt // (z pivot).2 = 0}
  let L := Fin n → JetLeg
  let f (l : L) (z : Z) : ℝ :=
    if Prod.fst ∘ z.val = l then ‖K.value n (Prod.fst ∘ z.val) (Prod.snd ∘ z.val)‖ else 0
  have hf (l : L) : Summable (f l) := by
    have hfin := (pinnedOrdinaryChild K κ b s hb hs hK hn pivot (fun _ => True) l).1
    let C : ℝ := (s ^ jetWordOrder l)⁻¹
    apply (hfin.mul_left C).of_nonneg_of_le
    · intro z
      exact ite_nonneg (norm_nonneg _) le_rfl
    · intro z
      have hlabel : (fun j => (z.val j).1) = Prod.fst ∘ z.val := rfl
      have hpos : (fun j => (z.val j).2) = Prod.snd ∘ z.val := rfl
      by_cases hl : Prod.fst ∘ z.val = l
      · have hpow : 0 < s ^ jetWordOrder l := pow_pos hs _
        let E := Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z.val)))
        let N := ‖K.value n l (Prod.snd ∘ z.val)‖
        have hexp : 1 ≤ E := Real.one_le_exp (mul_nonneg hκ ((Real.sqrt_nonneg _).trans
          (sqrt_diam_le_wickSpatialLength _)))
        have hnorm : ‖(K.rescaleJets s).value n l (Prod.snd ∘ z.val)‖ =
            (s ^ jetWordOrder l) * N := by
          unfold N
          simp only [JetKernel.rescaleJets, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hs.le]
        rw [hlabel, hpos]
        simp only [f, hl, true_and, ite_true, hnorm]
        change N ≤ (s ^ jetWordOrder l)⁻¹ * (E * (s ^ jetWordOrder l * N))
        calc
          N ≤ E * N := le_mul_of_one_le_left (norm_nonneg _) hexp
          _ = (s ^ jetWordOrder l)⁻¹ * (E * (s ^ jetWordOrder l * N)) := by
            symm
            calc
              _ = ((s ^ jetWordOrder l)⁻¹ * s ^ jetWordOrder l) * (E * N) := by ac_rfl
              _ = _ := by rw [inv_mul_cancel₀ hpow.ne', one_mul]
      · rw [hlabel, hpos]
        simp only [f, hl, true_and, ite_false, norm_zero, mul_zero, le_rfl]
  refine (summable_sum (s := Finset.univ) (fun l _ => hf l)).congr fun z => ?_
  exact Finset.sum_ite_eq_of_mem Finset.univ (Prod.fst ∘ z.val)
    (fun _ => ‖K.value n (Prod.fst ∘ z.val) (Prod.snd ∘ z.val)‖) (Finset.mem_univ _)

private theorem item5FieldSliceMajorized_jetKernel_of_pinned {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (pivot : Fin n)
    (h : Summable (fun z : {v : Fin n → JetLeg × Pt // (v pivot).2 = 0} =>
      ‖K.value n (Prod.fst ∘ z.val) (Prod.snd ∘ z.val)‖)) :
    Item5FieldSliceMajorized K.value n pivot :=
  ⟨_, h, fun _ => norm_nonneg _, fun t z =>
    (K.norm_translate n (Prod.fst ∘ z.val) (Prod.snd ∘ z.val) t).le⟩

/-- An ordinary kernel with finite joined norm controls every field-pinned
input slice, uniformly in the absolute field pivot. -/
theorem item5FieldSliceMajorized_of_joinedNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {n : ℕ} (hn : 2 ≤ n) (pivot : Fin n)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hK : wickJoinedNormAt K κ b s < ⊤) :
    Item5FieldSliceMajorized K.value n pivot :=
  item5FieldSliceMajorized_jetKernel_of_pinned K n pivot
    (item5_ordinaryPinnedCoefficient_summable_of_joinedNorm K hn pivot hκ hb hs hK)

/-- Degreewise multiplication of a coefficient retains the same field pin.
This applies to the incoming normalization and to a prescribed slope. -/
theorem Item5FieldSliceMajorized.mul_degree {K U : Raw} {n : ℕ} {pivot : Fin n}
    (h : Item5FieldSliceMajorized K n pivot) (c : ℂ)
    (hU : ∀ l x, U n l x = c * K n l x) :
    Item5FieldSliceMajorized U n pivot := by
  obtain ⟨A, hsum, hnonneg, hbound⟩ := h
  exact ⟨fun z => ‖c‖ * A z, hsum.mul_left _, fun z => mul_nonneg (norm_nonneg _) (hnonneg z),
    fun t z => by
      rw [hU, norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound t z) (norm_nonneg _)⟩

/-- The two actual spatial sites of a sine slope have finite support at any
field pivot. This absolute estimate is for production identification at a
fixed degree, where no weighted tree gain is inferred from it. -/
theorem item5FieldSliceMajorized_sineSlope (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (n : ℕ) (pivot : Fin n) : Item5FieldSliceMajorized (sineSlope p w a).value n pivot := by
  apply item5FieldSliceMajorized_jetKernel_of_pinned
  by_cases hn : n = 2
  · subst n
    let Y := {z : Fin 2 → JetLeg × Pt // (z pivot).2 = 0}
    let P : Finset Pt := {0, sineAxis a, -sineAxis a}
    let S := (Finset.univ : Finset (Fin 2)).pi (fun _ => (Finset.univ : Finset JetLeg).product P)
    let embed (u : (i : Fin 2) → i ∈ (Finset.univ : Finset (Fin 2)) → JetLeg × Pt) :=
      fun i => u i (Finset.mem_univ i)
    let F : Finset Y := (S.image embed).preimage Subtype.val Subtype.val_injective.injOn
    refine summable_of_ne_finset_zero (s := F) fun z hz => ?_
    by_contra h
    let l := Prod.fst ∘ z.val
    let x := Prod.snd ∘ z.val
    have hval : (sineSlope p w a).value 2 l x ≠ 0 := fun he => h (by rw [he, norm_zero])
    have hperm : ∃ π : Equiv.Perm (Fin 2), l ∘ π = jetQuadraticWord w JetMultiIndex.zero := by
      by_contra hp
      exact hval (sineSlope_value_eq_zero_of_no_perm p w a l x (fun π hπ => hp ⟨π, hπ⟩))
    obtain ⟨π, hπ⟩ := hperm
    obtain ⟨b, hb⟩ := sineSlope_mem_site_support p w a l x π hπ false hval
    change x (π 1) - x (π 0) = sineWickSite (some a) 0 b at hb
    have hpivot : x pivot = 0 := z.property
    have hdiff : x (π 1) - x (π 0) ∈ P := by
      rw [hb]
      cases b <;> simp [P, sineWickSite]
    have hrev : x (π 0) - x (π 1) ∈ P := by
      rw [← neg_sub]
      rw [hb]
      cases b <;> simp [P, sineWickSite]
    have hpositions (i : Fin 2) : x i ∈ P := by
      have hi : x i = x i - x pivot := by rw [hpivot, sub_zero]
      rw [hi, ← π.apply_symm_apply i, ← π.apply_symm_apply pivot]
      generalize π.symm i = i'
      generalize π.symm pivot = p'
      fin_cases i' <;> fin_cases p' <;> first | exact hdiff | exact hrev | simp [P]
    have hu : (fun i _ => z.val i) ∈ S :=
      Finset.mem_pi.mpr fun i _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, hpositions i⟩
    exact hz (Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨_, hu, rfl⟩))
  · have hz (z : {z : Fin n → JetLeg × Pt // (z pivot).2 = 0}) :
        (sineSlope p w a).value n (Prod.fst ∘ z.val) (Prod.snd ∘ z.val) = 0 :=
      sineSlope_value_eq_zero_of_ne_two p w a hn _ _
    simp only [hz, norm_zero, summable_zero]

/-- Every selected empty-word component on a positive sine shell has a
qualitative field-relative bound in the actual incoming units. The ordinary
remainder uses the joined norm, the on-site terms use their primitive
norms, and both split slope terms use their two-site support. -/
theorem Item5CenteredState.sineEmptyFieldSlice_of_joinedNorm
    {D : KernelChart} {j : ℕ} (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (hD : D.loc = .sine) (hj : j ≠ 0) (a : Item5InputComponent)
    {n : ℕ} (hn : 2 ≤ n) (pivot : Fin n) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hV : wickJoinedNormAt V.ordinary κ b (infraredScale D.shell j) < ⊤) :
    Item5FieldSliceMajorized ((V.component H Γ [] a).displacedRaw D.p) n pivot := by
  let v := (H (Fin.last j)).1
  let ζ := 1 + KernelChart.z H
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  cases a with
  | regular =>
    apply (item5FieldSliceMajorized_of_joinedNorm V.ordinary hn pivot hκ hb hs hV).mul_degree
      (ζ⁻¹ ^ (n / 2))
    intro l x
    simp only [component, hD, and_true, true_and, JetKernel.normalize, ζ,
      Item5InputComponent.Value.displacedRaw]
    rw [ite_eq_left hj]
  | quartic =>
    exact item5FieldSliceMajorized_of_joinedNorm (jetLocalQuartic D.p v.2.2) hn pivot hκ hb hs
      ((wickJoinedNormAt_jetLocalQuartic_le _ _ κ b s hs).trans_lt ENNReal.ofReal_lt_top)
  | mass w =>
    let K := jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * v.1 w)
    have hK : wickJoinedNormAt K κ b s < ⊤ :=
      (wickJoinedNormAt_jetLocalMass_le _ _ _ κ b s hs).trans_lt ENNReal.ofReal_lt_top
    exact (item5FieldSliceMajorized_of_joinedNorm K hn pivot hκ hb hs hK).mul_degree
      (ζ⁻¹ ^ (n / 2)) (fun _ _ => rfl)
  | oldSlope w u =>
    exact (item5FieldSliceMajorized_sineSlope D.p w u n pivot).mul_degree
      (ζ⁻¹ * (v.2.1 w u + KernelChart.z H * D.unitJet w u)) (fun _ _ => rfl)
  | kinetic w u =>
    exact (item5FieldSliceMajorized_sineSlope D.p w u n pivot).mul_degree
      (ζ⁻¹ * -(KernelChart.z H * D.unitJet w u)) (fun _ _ => rfl)

/-- At a positive sine shell, obtain production branching summability from
the ordinary remainder budget and the positive remainder envelopes. The
source order of each actual allocated word selects its predecessor
envelope, including allocations that are empty on some siblings. -/
theorem Item5PrimitivePrefix.colorComponentsSummable_sine_of_remainderEnvelopes
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ) (hj : j ≠ 0) (hD : D.loc = .sine)
    (e : PosWord) {n : ℕ} (d : Item5FieldColor (n + 1))
    (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    {κ b c₁ cΓ R : ℝ}
    (S : SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R)
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    (C : ℕ → ENNReal) (hC : ∀ m < (e.1 :: e.2).length, C m < ⊤)
    (hE : ∀ m < (e.1 :: e.2).length, Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      let s := infraredScale D.shell j
      r.weight κ b s s u *
        ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ) (C m)) :
    B.ColorComponentsSummable j e d l x := by
  apply B.colorComponentsSummable_of_fieldSlices j e d l x S hκ
  intro owner i a pivot ha
  let c := d.datum
  let H : Hist j := fun k => B.history k.val
  let V := B.centeredProductionState j
  let f := subword (e.1 :: e.2) owner i
  have hn : c.degree i + 2 = (c.family.words i).length := (c.length i).symm
  have hdegree : 2 ≤ (c.family.words i).length := by rw [← hn]; omega
  change a ∈ Item5CenteredState.selection D j f at ha
  change Item5FieldSliceMajorized ((V.component H (B.source j) f a).displacedRaw D.p)
    (c.family.words i).length pivot
  by_cases hf : f = []
  · rw [hf]
    exact V.sineEmptyFieldSlice_of_joinedNorm H (B.source j) hD hj a hdegree pivot hκ hb hO
  · let m := f.length - 1
    have hlen : m + 1 = f.length := by
      have hl := List.length_pos_iff.mpr hf
      dsimp only [m]
      omega
    have hm : m < (e.1 :: e.2).length := by
      have hle : f.length ≤ (e.1 :: e.2).length :=
        (List.length_filterMap_le _ _).trans_eq List.length_ofFn
      omega
    let ea (k : Fin (m + 1)) := f.get (Fin.cast hlen k)
    have he : List.ofFn ea = f := by
      exact (List.ofFn_congr hlen.symm f.get).symm.trans (List.ofFn_get f)
    have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    apply item5FieldSliceMajorized_of_summable
    have ha' : a ∈ Item5CenteredState.selection D j (List.ofFn ea) := he.symm ▸ ha
    have h := V.summable_positiveComponent_of_envelope (n := c.degree i) H (B.source j)
      ea a ha' κ b (infraredScale D.shell j) (infraredScale D.shell j) hκ hb hs (hC m hm) (hE m hm)
    rw [he] at h
    exact hn ▸ h

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The same relative envelope that dominates the moving finite remainder
dominates its pointwise production limit. In particular the result keeps
one bound for all absolute source anchors. -/
theorem sourcePrefix_env_of_movingRemainder
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j m : ℕ)
    (κ b s t : ℝ) {cap : ENNReal}
    (hconv : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y)))
    (hEnv : Env (fun u (r : Item5RelativeSourceSlot m) => ⨆ F : Item5Cutoff,
      r.weight κ b s t u * ‖(r.atAnchor u).read (B.centeredPrefix F.1 j)‖ₑ) cap) :
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight κ b s t u *
        ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ) cap := by
  apply hEnv.of_le _ le_rfl
  intro u r
  let p := r.atAnchor u
  let W := r.weight κ b s t u
  have hW : W ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp : p.word ≠ [] := by
    intro h
    have hlen : p.word.length = m + 1 := by simp [p, Item5RelativeSourceSlot.atAnchor]
    rw [h, List.length_nil] at hlen
    omega
  let f : PosWord := (p.word.head hp, p.word.tail)
  have hf : f.1 :: f.2 = p.word := List.cons_head_tail hp
  have hfin (F : Item5Cutoff) : p.read (B.centeredPrefix F.1 j) =
      (B.centeredPrefix F.1 j).source f p.degree p.legs p.positions := by
    unfold Item5RemainderSlot.read
    rw [← hf]
    rfl
  have hprod : Item5Expansion.positiveWords (B.sourcePrefix j) p.word =
      B.sourcePrefix j f := by
    rw [← hf]
    rfl
  have ht : Tendsto (fun F : Item5Cutoff => W * ‖p.read (B.centeredPrefix F.1 j)‖ₑ)
      Item5Cutoff.exhaustion (𝓝 (W * ‖B.sourcePrefix j f p.degree p.legs p.positions‖ₑ)) := by
    exact (((ENNReal.continuous_const_mul hW).comp continuous_enorm).continuousAt.tendsto.comp
      (hconv f p.degree p.legs p.positions)).congr (fun F => by simp only [Function.comp_apply, hfin])
  let cutoffNeBot := Item5Cutoff.exhaustion_neBot
  change W * ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ ≤ _
  rw [hprod]
  exact le_of_tendsto ht (Eventually.of_forall fun F => le_iSup (fun G : Item5Cutoff =>
    W * ‖p.read (B.centeredPrefix G.1 j)‖ₑ) F)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The moving positive fields tend to the prescribed production fields and
their contracted part has the signed production color sum. The positive
sine case derives the fixed-label raw summability from predecessor norms;
the Taylor and initial cases use their original regular color limit. -/
theorem tendsto_field_and_hasSum_of_remainderEnvelopes
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    {κ b c₁ cΓ R : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hS : D.loc = .sine → j ≠ 0 →
      Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R))
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n + 1, l, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y)))
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    (C : ℕ → ENNReal) (hC : ∀ m < (e.1 :: e.2).length, C m < ⊤)
    (hE : ∀ m < (e.1 :: e.2).length, Env (fun u (r : Item5RelativeSourceSlot m) =>
      let s := infraredScale D.shell j
      ⨆ F : Item5Cutoff, r.weight κ b s s u *
        ‖(r.atAnchor u).read (B.centeredPrefix F.1 j)‖ₑ) (C m)) :
    let H : Hist j := fun i => B.history i.val
    let V (F : Item5Cutoff) := B.centeredPrefix F.1 j
    let U := B.sourcePrepared j
    let g := B.paired j
    let f := e.1 :: e.2
    let J := orderedField g U f (n + 1) l x
    Tendsto (fun F => (V F).field H (B.source j) (F.1.lattice j) g f (n + 1) l x)
      Item5Cutoff.exhaustion (𝓝 J) ∧
      HasSum (fun d : Item5FieldColor (n + 1) => d.productionCoefficient g U f l x)
        (J - U f (n + 1) l x) := by
  by_cases hreg : D.loc = .taylor ∨ j = 0
  · exact B.tendsto_field_and_hasSum_regular_of_cutoffMass hValid j e l x hreg hK hmass
      hordinary hsource
  · have hloc : D.loc = .sine := by
      cases hD : D.loc
      · exact (hreg (Or.inl hD)).elim
      · rfl
    have hj : j ≠ 0 := fun h => hreg (Or.inr h)
    obtain ⟨S⟩ := hS hloc hj
    refine B.tendsto_field_and_hasSum_of_cutoffMass_and_componentSummability hValid j e l x
      hK hmass hordinary hsource (fun d _ => ?_)
    exact B.colorComponentsSummable_sine_of_remainderEnvelopes j hj hloc e d l x S hκ hb hO C hC
      (fun m hm => B.sourcePrefix_env_of_movingRemainder j m κ b
        (infraredScale D.shell j) (infraredScale D.shell j) hsource (hE m hm))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- For two or more sources, the actual chronological occurrence series
sums to the production remainder difference from the finite cutoff bounds
and the predecessor limits. At a positive sine shell the branching-color
convergence uses the predecessor envelopes at the allocated orders. -/
theorem hasSum_higherRemainder_of_predecessorEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j m n : ℕ) (p : Fin (m + 2) → CoefficientRgEdge)
    (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) {cap : ENNReal} (hcap : cap < ⊤) :
    let s := infraredScale D.shell j
    let e : PosWord := (p 0, List.ofFn (p ∘ Fin.succ))
    let o := Item5Observation.remainder e (n + 1) l x
    (∀ F : Item5Cutoff, (∑' k, jointSectorMass
      (finiteMassKernel X Y F.1 F.2 hValid j 1) κ b (infraredScale D.shell (j + 1))
      k (m + 1)) ≤ cap) →
    (∀ B ∈ ({X, Y} : Set (Item5PrimitivePrefix D)),
      (D.loc = .sine → j ≠ 0 → ∃ c₁ cΓ R,
        Nonempty (SineBranchShellControl (B.paired j) κ s c₁ cΓ R)) ∧
      (∀ k a y, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y))) ∧
      (∀ f k a y, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
        Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y))) ∧
      wickJoinedNormAt (B.ordinaryRemainder j) κ b s < ⊤ ∧
      (∃ C : ℕ → ENNReal, (∀ r < m + 2, C r < ⊤) ∧
        ∀ r < m + 2, Env (fun u (a : Item5RelativeSourceSlot r) => ⨆ F : Item5Cutoff,
          a.weight κ b s s u * ‖(a.atAnchor u).read (B.centeredPrefix F.1 j)‖ₑ) (C r)) ∧
      ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Item5Cutoff,
        (B.addressFieldRows j ⟨e.1 :: e.2, n + 1, l, x⟩ (B.addressRemainder j)).cutoffMass F
          (fun _ _ _ => 1) ≤ K) →
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro s e o hmarked hside A
  have horder : (e.1 :: e.2).length = m + 2 := by simp [e]
  have he : e.2 ≠ [] := by
    intro he
    simp [he] at horder
  have hone (B : Item5PrimitivePrefix D) (hB : B ∈ ({X, Y} : Set (Item5PrimitivePrefix D))) :
      Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 j o)
        Item5Cutoff.exhaustion (𝓝 (production B j o)) := by
    obtain ⟨hS, ho, hs, hO, ⟨C, hC, hE⟩, K, hK, hm⟩ := hside B hB
    have hC' (r : ℕ) (hr : r < (e.1 :: e.2).length) := hC r (horder ▸ hr)
    apply tendsto_finiteRemainder_of_fieldLimit B j e he (n + 1) l x
    by_cases hreg : D.loc = .taylor ∨ j = 0
    · exact (B.tendsto_field_and_hasSum_regular_of_cutoffMass hValid j e l x hreg hK hm ho hs).1
    · have hloc : D.loc = .sine := by
        cases hD : D.loc
        · exact (hreg (Or.inl hD)).elim
        · rfl
      have hj : j ≠ 0 := fun h => hreg (Or.inr h)
      obtain ⟨c₁, cΓ, R, S⟩ := hS hloc hj
      exact (B.tendsto_field_and_hasSum_of_remainderEnvelopes hValid j e l x hκ hb
        (fun _ _ => S) hK hm ho hs hO C hC' (fun r hr => hE r (horder ▸ hr))).1
  exact hasSum_remainder_of_finiteMass_and_limits X Y hValid j (m + 1) (n + 1) p l x κ b hb
    hcap hmarked ((hone Y (Set.mem_insert_of_mem _ rfl)).sub (hone X (Set.mem_insert _ _)))

end TiltedIsing.Impl.RG.Packet3.Item5Observation

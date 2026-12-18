-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.RouteBProjectedPairSmearing
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
import TiltedIsing.Impl.RG.RouteBProjectedUnitShellsOn
import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalRoots
import TiltedIsing.Impl.RG.RouteBCalibrationPreparedAtPrices
import TiltedIsing.Impl.RG.RouteBCalibrationUnscaledSectors

import TiltedIsing.Impl.RG.RouteBCalibrationFieldAllocation
import TiltedIsing.Impl.RG.RouteBCalibrationPreparedStep
import TiltedIsing.Impl.RG.RouteBProjectedColorTestReplacement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalMarks
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocationWord
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelSource


/-! # Joint smearing through ordered field roots at every source order -/

namespace TiltedIsing.Impl.RG.Packet3

/-- Each allocated source slot uses its own profile and colour in the
tested replacement at the next shell. -/
private theorem fieldAllocation_tested_eq_of_childTests
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (U V : SourceWord → Raw) (K : JetKernel D.shell.p)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hU : U [] = K.value) (hV : V [] = K.value)
    (owner : Fin (m + 1) → Fin (r + 1)) (A : Fin (m + 1) → Pt → ℂ)
    (c : Fin (m + 1) → Fin 3) :
    let l (i : Fin (r + 1)) := (item5AllocationSlots owner i).length
    let e (i : Fin (r + 1)) := item5AllocationSlotsEquiv owner i
    let P (i : Fin (r + 1)) (W : SourceWord → Raw) :=
      routeBSmearWord (fun t => A (e i t).val) (fun t => c (e i t).val) W
    (∀ W ∈ ({U,V} : Set _), ∀ i, 0 < l i →
      Summable (fun z : (Fin (l i) → Pt) × (Fin (d.family.words i).length → JetLeg × Pt) =>
        ‖(∏ t, A (e i t).val (z.1 t)) *
          W (List.ofFn (fun t => (z.1 t,c (e i t).val))) (d.family.words i).length
            (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) →
    (∀ i, 0 < l i →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words i).length (P i U) (P i V)) →
    let g := sourceRGPairing D shells j
    let F (W : SourceWord → Raw) (u : Fin (m + 1) → Pt) : Raw := fun n a x =>
      (∏ t, A t (u t)) * sourceRGRawColorContraction g (r + 1) d
        (fun i => W (sourceAllocatedDirections owner (fun t => (u t,c t)) i)) n a x
    (∀ W ∈ ({U,V} : Set _), ∀ a : Fin d.external → JetLeg,
      Summable (fun z : (Fin d.external → Pt) × (Fin (m + 1) → Pt) =>
        ‖F W z.2 d.external a z.1‖)) ∧
    RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) d.external
      (fun n a x => ∑' u, F U u n a x) (fun n a x => ∑' u, F V u n a x) := by
  classical
  intro l e P hPos hTest g F
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hData (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _)) (a : Fin d.external → JetLeg) :
      Summable (fun z : (Fin d.external → Pt) × (Fin (m + 1) → Pt) =>
        ‖F W z.2 d.external a z.1‖) ∧
      ∀ x, (∑' u, F W u d.external a x) =
        sourceRGRawColorContraction g (r + 1) d (fun i => P i W) d.external a x := by
    have hOrd : W [] = K.value := by
      rcases Set.mem_insert_iff.mp hW with rfl | h
      · exact hU
      · rw [Set.mem_singleton_iff.mp h]
        exact hV
    exact routeB_fieldAllocation_smear_of_childPositionMass G hs hρ d W K hK hOrd
      owner A c a (hPos W hW)
  have hu : U ∈ ({U,V} : Set _) := Set.mem_insert _ _
  have hv : V ∈ ({U,V} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  refine ⟨fun W hW a => (hData W hW a).1, ?_⟩
  let marked := Finset.univ.filter (fun i => 0 < l i)
  have hRoot : owner 0 ∈ marked := by
    simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and]
    exact List.length_pos_of_mem (item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩)
  have hOrd (i : Fin (r + 1)) (hi : i ∉ marked) (W : SourceWord → Raw) :
      P i W = W [] := by
    have hz : l i = 0 := by
      simpa only [marked, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, nonpos_iff_eq_zero]
        using hi
    let : IsEmpty (Fin (l i)) := ⟨fun t => Nat.not_lt_zero t.val (hz ▸ t.isLt)⟩
    let : Unique (Fin (l i) → Pt) := ⟨⟨fun _ => 0⟩, fun _ => funext fun t => isEmptyElim t⟩
    funext n a x
    unfold P routeBSmearWord
    rw [tsum_fintype, Fintype.sum_unique]
    have hWord (u : Fin (l i) → Pt) :
        (List.ofFn (fun t => ((u t,c (e i t).val) : CoefficientRgEdge))) = [] :=
      List.length_eq_zero_iff.mp (by simpa only [List.length_ofFn] using hz)
    simp only [Finset.prod_of_isEmpty, one_mul]
    exact congrArg (fun w : SourceWord => W w n a x) (hWord default)
  have hTest' := sourceRGRawColorContraction_tested_eq_of_markedChildren D shells j H d
    (fun i => P i U) (fun i => P i V) marked (owner 0) hRoot hs hρ
    (fun i hi => ⟨K,hK,(hOrd i hi U).trans hU,
      (hOrd i hi V).trans (hV.trans (hU.symm.trans (hOrd i hi U).symm))⟩)
    (fun i hi => hTest i (Finset.mem_filter.mp hi).2)
  intro φ hφ
  simpa only [(hData U hu _).2, (hData V hv _).2] using hTest' φ hφ

private theorem wordAllocate_smeared_tested_eq
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (U V : SourceWord → Raw)
    (A : Fin m → Pt → ℂ) (c : Fin m → Fin 3) (S : Set ℂ)
    (hAlign : ∀ owner : Fin m → Fin (r + 1),
      let row (W : SourceWord → Raw) (z : (Fin m → Pt)) : Raw := fun n a x =>
        (∏ i, A i (z i)) * sourceRGRawColorContraction g (r + 1) d
          (fun i => W (sourceAllocatedDirections owner (fun j => (z j,c j)) i)) n a x
      let smear (W : SourceWord → Raw) : Raw := fun n a x => ∑' z, row W z n a x
      (∀ W ∈ ({U,V} : Set _), ∀ a : Fin d.external → JetLeg,
        Summable (fun z : (Fin d.external → Pt) × ((Fin m → Pt)) =>
          ‖row W z.2 d.external a z.1‖)) ∧
      RouteBTestedEq Real.pi S d.external (smear U) (smear V)) :
    let F (W : SourceWord → Raw) : Raw :=
      routeBSmearWord A c (fun w n a x =>
        allocate w W (fun K => sourceRGRawColorContraction g (r + 1) d K n a x))
    RouteBTestedEq Real.pi S d.external (F U) (F V) := by
  classical
  intro F φ hφ
  let O := Fin m → Fin (r + 1)
  let Z := (Fin m → Pt)
  let Y := Fin d.external → Pt
  let factor (owner : O) : ℂ :=
    (m.factorial : ℂ)⁻¹ * ∏ i, ((Fintype.card {l : Fin m // owner l = i}).factorial : ℂ)
  let row (f : O) (W : SourceWord → Raw) (z : Z) : Raw := fun n a x =>
    (∏ i, A i (z i)) * sourceRGRawColorContraction g (r + 1) d
      (fun i => W (sourceAllocatedDirections f (fun j => (z j,c j)) i)) n a x
  let term (f : O) (W : SourceWord → Raw) : Raw := fun n a x => ∑' z, row f W z n a x
  let test (a : Fin d.external → JetLeg) (x : Y) := ∏ i, φ.jetValue i (a i) (x i)
  have hRaw (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _))
      (a : Fin d.external → JetLeg) (x : Y) :
      F W d.external a x = ∑ f, factor f * term f W d.external a x := by
    have hRow (f : O) : Summable (fun z : Z => factor f * row f W z d.external a x) :=
      ((((hAlign f).1 W hW a).prod_factor x).of_norm.mul_left (factor f))
    calc
      F W d.external a x = ∑' z, ∑ f : O, factor f * row f W z d.external a x := by
        unfold F routeBSmearWord
        apply tsum_congr
        intro z
        let v (i : Fin m) : CoefficientRgEdge := (z i,c i)
        let E : O ≃ (Fin (List.ofFn v).length → Fin (r + 1)) :=
          Equiv.arrowCongr (finCongr List.length_ofFn.symm) (Equiv.refl _)
        change (∏ i, A i (z i)) * allocate (List.ofFn v) W _ = _
        unfold allocate
        rw [← E.sum_comp]
        simp only [List.length_ofFn, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        have hf (i : Fin (r + 1)) :
            subword (List.ofFn v) (E f) i = sourceAllocatedDirections f v i :=
          emittedNative_subword_ofFn v f i
        have hLen (i : Fin (r + 1)) :
            (subword (List.ofFn v) (E f) i).length = Fintype.card {l : Fin m // f l = i} := by
          let e : {l : Fin (List.ofFn v).length // E f l = i} ≃ {l : Fin m // f l = i} :=
            (finCongr (List.length_ofFn (f := v))).subtypeEquiv (fun _ => Iff.rfl)
          simpa only [Fintype.card_fin] using
            Fintype.card_congr ((item5SubwordSlotEquiv (List.ofFn v) (E f) i).trans e)
        have hChild : (fun i => W (subword (List.ofFn v) (E f) i)) =
            fun i => W (sourceAllocatedDirections f v i) := funext fun i => congrArg W (hf i)
        simp only [row, factor, hLen, hChild, v]
        ring
      _ = ∑ f, factor f * term f W d.external a x := by
        rw [Summable.tsum_finsetSum (fun f _ => hRow f)]
        simp only [tsum_mul_left, term]
  have hTested (f : O) := (hAlign f).2 φ hφ
  have hSum (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _))
      (hT : ∀ f : O, ∀ a, Summable (fun x => term f W d.external a x * test a x)) :
      (∀ a, Summable (fun x => F W d.external a x * test a x)) ∧
      (∑ a, ∑' x, F W d.external a x * test a x) =
        ∑ f, factor f * (∑ a, ∑' x, term f W d.external a x * test a x) := by
    have hRewrite (a : Fin d.external → JetLeg) (x : Y) :
        F W d.external a x * test a x =
          ∑ f, factor f * (term f W d.external a x * test a x) := by
      rw [hRaw W hW, Finset.sum_mul]
      simp only [mul_assoc]
    have hTerms (a : Fin d.external → JetLeg) (f : O) :
        Summable (fun x => factor f * (term f W d.external a x * test a x)) :=
      (hT f a).mul_left _
    refine ⟨fun a => (summable_sum (s := Finset.univ) (fun f _ => hTerms a f)).congr
      (fun x => (hRewrite a x).symm), ?_⟩
    simp_rw [hRewrite, Summable.tsum_finsetSum (fun f _ => hTerms _ f), tsum_mul_left]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hu : U ∈ ({U,V} : Set _) := Set.mem_insert _ _
  have hv : V ∈ ({U,V} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have h1 := hSum U hu (fun f => (hTested f).1)
  have h2 := hSum V hv (fun f => (hTested f).2.1)
  refine ⟨h1.1, h2.1, ?_⟩
  change (∑ a, ∑' x, F U d.external a x * test a x) =
    ∑ a, ∑' x, F V d.external a x * test a x
  rw [h1.2, h2.2]
  exact Finset.sum_congr rfl (fun f _ => congrArg (factor f * ·) (hTested f).2.2)

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 MeasureTheory
open scoped MeasureTheory

/-- Absolute mass over the second relative anchor, field coordinates and roots
allows both labelled profiles to be summed through the signed ordered field.
The first profile pays the common translation. -/
private theorem orderedWord_smear_roots_of_relativeRootMass {p : Fin 2 → ℝ × ℝ}
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (g : JetKernelOneStepPairingData p) {m : ℕ} (A : Fin (m + 1) → Pt → ℂ)
    (hA : ∀ i, Summable fun u => ‖A i u‖)
    (c : Fin (m + 1) → Fin 3) {n : ℕ} (a : Fin n → JetLeg)
    (hOrigin : Summable fun q : (Fin m → Pt) × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖orderedFieldRoot g U (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i, c i))) q.2.1 n a q.2.2‖) :
    let W (q : (Fin (m + 1) → Pt)) : SourceWord := List.ofFn (fun i => (q i,c i))
    Summable (fun y : ((Fin (m + 1) → Pt)) × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖(∏ i, A i (y.1 i)) * orderedFieldRoot g U (W y.1) y.2.1 n a y.2.2‖) ∧
    ∀ x : Fin n → Pt,
      routeBSmearWord A c (orderedField g U) n a x =
        ∑' i, ∑' q : (Fin (m + 1) → Pt), (∏ i, A i (q i)) * orderedFieldRoot g U (W q) i n a x := by
  intro W
  let X := OrderedFieldRoot × (Fin n → Pt)
  let M (i : Fin m) : ℝ := ∑' v, ‖A i.succ v‖
  let tail (q : Fin (m + 1) → Pt) (i : Fin m) := q i.succ - q 0
  let f (q : (Fin m → Pt) × X) :=
    ‖orderedFieldRoot g U (W (Fin.cons 0 q.1)) q.2.1 n a q.2.2‖
  let E (y : (Fin (m + 1) → Pt) × X) : Pt × ((Fin m → Pt) × X) :=
    (y.1 0, tail y.1, y.2.1, fun j => y.2.2 j - selectedPatchFourierCoord (y.1 0))
  have hE : Function.Injective E := by
    intro y z h
    have hRoot : y.1 0 = z.1 0 := congrArg Prod.fst h
    have hTail (i : Fin m) : tail y.1 i = tail z.1 i := congrArg (fun v => v.2.1 i) h
    have hField (j : Fin n) : y.2.2 j - selectedPatchFourierCoord (y.1 0) =
        z.2.2 j - selectedPatchFourierCoord (z.1 0) := congrArg (fun v => v.2.2.2 j) h
    apply Prod.ext
    · funext i
      refine Fin.cases hRoot (fun l => by
        simpa only [tail, hRoot, sub_left_inj] using hTail l) i
    · apply Prod.ext
      · exact congrArg (fun v => v.2.2.1) h
      · funext j
        simpa only [hRoot, sub_left_inj] using hField j
  have hTranslate (q : Fin (m + 1) → Pt) (i : OrderedFieldRoot) (x : Fin n → Pt) :
      ‖orderedFieldRoot g U (W q) i n a x‖ =
        f (tail q, i, fun j => x j - selectedPatchFourierCoord (q 0)) := by
    let t := selectedPatchFourierCoord (q 0)
    have ht : selectedPatchFourierCoord t = q 0 := by
      ext <;> simp [t, selectedPatchFourierCoord]
    have hWord : (W (Fin.cons 0 (tail q))).map (physicalT2ShiftEdge t) = W q := by
      simp only [W, List.map_ofFn]
      congr 1
      funext l
      refine Fin.cases ?_ (fun j => ?_) l
      · simp [physicalT2ShiftEdge, ht]
      · simp [physicalT2ShiftEdge, ht, tail]
    have h := hU.orderedFieldRoot g (W (Fin.cons 0 (tail q))) t i n a (fun j => x j - t)
    rw [hWord] at h
    simp only [sub_add_cancel] at h
    simp only [f, h, norm_mul, renormalizedLatticeCharacter_norm, mul_one, t]
  have hM : 0 ≤ ∏ i, M i := Finset.prod_nonneg fun i _ => tsum_nonneg fun _ => norm_nonneg _
  have hMajor : Summable (fun y : Pt × ((Fin m → Pt) × X) => ‖A 0 y.1‖ * (∏ i, M i) * f y.2) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (mul_nonneg (norm_nonneg _) hM)
      (norm_nonneg _))).2
    refine ⟨fun u => hOrigin.mul_left (‖A 0 u‖ * (∏ i, M i)), ?_⟩
    simpa only [tsum_mul_left, mul_assoc] using (hA 0).mul_right ((∏ i, M i) * ∑' q, f q)
  have hJoint : Summable (fun y : (Fin (m + 1) → Pt) × X =>
      ‖(∏ i, A i (y.1 i)) * orderedFieldRoot g U (W y.1) y.2.1 n a y.2.2‖) := by
    refine (hMajor.comp_injective hE).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro y
    simp only [Function.comp_apply, E, norm_mul, norm_prod, Fin.prod_univ_succ, hTranslate]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      (hA i.succ).le_tsum _ fun _ _ => norm_nonneg _
  refine ⟨hJoint, fun x => ?_⟩
  let F (y : ((Fin (m + 1) → Pt)) × OrderedFieldRoot) :=
    (∏ i, A i (y.1 i)) * orderedFieldRoot g U (W y.1) y.2 n a x
  let pack (y : ((Fin (m + 1) → Pt)) × OrderedFieldRoot) : ((Fin (m + 1) → Pt)) × X := (y.1, y.2, x)
  have hPack : Function.Injective pack := by
    intro y z e
    have hAnchors := congrArg (fun w : ((Fin (m + 1) → Pt)) × X => w.1) e
    have hRoot := congrArg (fun w : ((Fin (m + 1) → Pt)) × X => w.2.1) e
    exact Prod.ext hAnchors hRoot
  have hF : Summable F := (hJoint.comp_injective hPack).of_norm
  have hRoot (q : (Fin (m + 1) → Pt)) :
      Summable (fun i => ‖orderedFieldRoot g U (W q) i n a x‖) := by
    let embed (i : OrderedFieldRoot) : (Fin m → Pt) × X := (tail q, i, fun j => x j - selectedPatchFourierCoord (q 0))
    have hInjective : Function.Injective embed := fun _ _ e => congrArg (fun v => v.2.1) e
    exact (hOrigin.comp_injective hInjective).congr (fun i => (hTranslate q i x).symm)
  calc
    _ = ∑' q, ∑' i, F (q, i) := by
      apply tsum_congr
      intro q
      change (∏ i, A i (q i)) * orderedField g U (W q) n a x = _
      rw [orderedField_eq_tsum_roots_of_summable _ _ _ _ _ _ (hRoot q)]
      exact tsum_mul_left.symm
    _ = ∑' y, F y := hF.tsum_prod.symm
    _ = ∑' i, ∑' q, F (q, i) := by
      rw [← (Equiv.prodComm OrderedFieldRoot ((Fin (m + 1) → Pt))).tsum_eq F]
      exact hF.prod_symm.tsum_prod

private theorem orderedWord_tested_eq_of_relativeRootTests
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U V : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (hV : PhysicalT2SourceCovariant p V)
    {m : ℕ} (A : Fin (m + 1) → Pt → ℂ) (hA : ∀ i, Summable fun u => ‖A i u‖)
    (c : Fin (m + 1) → Fin 3) (n : ℕ) (R : ℝ) (S : Set ℂ)
    (hMassU : ∀ a : Fin n → JetLeg, Summable (fun q : (Fin m → Pt) × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖orderedFieldRoot g U (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i, c i))) q.2.1 n a q.2.2‖))
    (hMassV : ∀ a : Fin n → JetLeg, Summable (fun q : (Fin m → Pt) × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖orderedFieldRoot g V (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i, c i))) q.2.1 n a q.2.2‖))
    (hRoot : ∀ i : OrderedFieldRoot,
      RouteBTestedEq R S n (routeBSmearWord A c (fun w => orderedFieldRoot g U w i))
        (routeBSmearWord A c (fun w => orderedFieldRoot g V w i))) :
    RouteBTestedEq R S n (routeBSmearWord A c (orderedField g U))
      (routeBSmearWord A c (orderedField g V)) := by
  intro φ hφ
  let J := OrderedFieldRoot
  let Y := Fin n → Pt
  let tested (W : SourceWord → Raw) (a : Fin n → JetLeg) (i : J) (x : Y) :=
    routeBSmearWord A c (fun w => orderedFieldRoot g W w i) n a x *
      ∏ l, φ.jetValue l (a l) (x l)
  let coeff (W : SourceWord → Raw) (a : Fin n → JetLeg) (x : Y) :=
    routeBSmearWord A c (orderedField g W) n a x * ∏ l, φ.jetValue l (a l) (x l)
  have assemble (W : SourceWord → Raw) (hW : PhysicalT2SourceCovariant p W)
      (hWmass : ∀ a : Fin n → JetLeg, Summable (fun q : (Fin m → Pt) × (J × Y) =>
        ‖orderedFieldRoot g W (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i, c i))) q.2.1 n a q.2.2‖))
      (a : Fin n → JetLeg) :
      Summable (coeff W a) ∧
      Summable (fun i => ∑' x, tested W a i x) ∧
      (∑' x, coeff W a x) = ∑' i, ∑' x, tested W a i x := by
    obtain ⟨hAbs, hSplit⟩ := orderedWord_smear_roots_of_relativeRootMass hW
      g A hA c a (hWmass a)
    let F (q : (J × Y) × (Fin (m + 1) → Pt)) :=
      (∏ i, A i (q.2 i)) * orderedFieldRoot g W (List.ofFn (fun i => (q.2 i, c i))) q.1.1 n a q.1.2
    let P (x : Y) := ∏ l, φ.jetValue l (a l) (x l)
    let M := ∏ l, ∫ k, ‖((φ l (a l).1).jet (a l).2).density k‖
      ∂((φ l (a l).1).jet (a l).2).spectralMeasure
    have hTest (x : Y) : ‖P x‖ ≤ M := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun l _ => ((φ l (a l).1).jet (a l).2).norm_value_le _)
    have hF : Summable (fun q => F q * P q.1.2) := by
      have hF' : Summable (fun q => ‖F q‖) := hAbs.prod_symm
      apply Summable.of_norm
      refine (hF'.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro q
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hTest q.1.2) (norm_nonneg _)
    have hTested : Summable (fun q : J × Y => tested W a q.1 q.2) := by
      refine hF.prod.congr (fun q => ?_)
      simp only [tested, routeBSmearWord, F, P, tsum_mul_right]
    have hCoeff (x : Y) : coeff W a x = ∑' i, tested W a i x := by
      unfold coeff
      rw [hSplit x, ← tsum_mul_right]
      apply tsum_congr
      intro i
      simp only [tested, routeBSmearWord]
    refine ⟨hTested.prod_symm.prod.congr (fun x => (hCoeff x).symm), hTested.prod, ?_⟩
    simp_rw [hCoeff]
    exact hTested.prod_symm.tsum_prod.symm.trans
      (((Equiv.prodComm Y J).tsum_eq (fun q : J × Y => tested W a q.1 q.2)).trans
        hTested.tsum_prod)
  have hLeft (a : Fin n → JetLeg) := assemble U hU hMassU a
  have hRight (a : Fin n → JetLeg) := assemble V hV hMassV a
  refine ⟨fun a => (hLeft a).1, fun a => (hRight a).1, ?_⟩
  change (∑ a, ∑' x, coeff U a x) = ∑ a, ∑' x, coeff V a x
  simp_rw [(hLeft _).2.2, (hRight _).2.2]
  rw [← Summable.tsum_finsetSum (fun a _ => (hLeft a).2.1),
    ← Summable.tsum_finsetSum (fun a _ => (hRight a).2.1)]
  exact tsum_congr fun i => (hRoot i φ hφ).2.2

/-- Every higher source word has the same prepared input at shell one. -/
private theorem sourcePrepared_one_eq_of_two_le {D : KernelChart}
    (U : Item5PrescribedExpansion D) (w : SourceWord) (hw : 2 ≤ w.length) :
    U.toPrimitive.sourcePrepared 1 w = U.withoutLocalMass.toPrimitive.sourcePrepared 1 w := by
  rcases w with _ | ⟨e, es⟩
  · simp at hw
  rcases es with _ | ⟨f, fs⟩
  · simp at hw
  rw [U.withoutLocalMass_sourcePrepared_one]
  funext n a x
  simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
    List.cons_ne_nil, and_false, ite_false]

/-- The outgoing field test propagates through the complete ordered
field at any positive source arity. -/
private theorem orderedWord_outgoing_tested_eq
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (U V : SourceWord → Raw) (K : JetKernel D.shell.p)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hU : U [] = K.value) (hV : V [] = K.value)
    (hCovU : PhysicalT2SourceCovariant D.shell.p U)
    (hCovV : PhysicalT2SourceCovariant D.shell.p V)
    (r : ℝ) {m : ℕ} (A : Fin (m + 1) → Pt → ℂ) (c : Fin (m + 1) → Fin 3)
    (hA : ∀ i, RouteBBandProfile r (A i)) (n : ℕ) (hn : 2 ≤ n)
    (hPos : ∀ W ∈ ({U,V} : Set _), ∀ (l q : ℕ), 0 < l → 2 ≤ q →
      ∀ (B : Fin l → Pt → ℂ) (b : Fin l → Fin 3), (∀ i, RouteBBandProfile r (B i)) →
      Summable (fun z : (Fin l → Pt) × (Fin q → JetLeg × Pt) =>
        ‖(∏ t, B t (z.1 t)) * W (List.ofFn (fun t => (z.1 t,b t))) q
          (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (hPrev : ∀ (l q : ℕ), 0 < l → 2 ≤ q →
      ∀ (B : Fin l → Pt → ℂ) (b : Fin l → Fin 3), (∀ i, RouteBBandProfile r (B i)) →
        RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) q
          (routeBSmearWord B b U) (routeBSmearWord B b V)) :
    let g := sourceRGPairing D shells j
    (∀ W ∈ ({U,V} : Set _), ∀ a : Fin n → JetLeg,
      Summable (fun q : (Fin m → Pt) × (OrderedFieldRoot × (Fin n → Pt)) =>
        ‖orderedFieldRoot g W
          (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i,c i))) q.2.1 n a q.2.2‖)) →
    RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n
      (routeBSmearWord A c (orderedField g U)) (routeBSmearWord A c (orderedField g V)) := by
  intro g hMass
  have hColor {k : ℕ} (d : JetKernelOneStepColorDatum (k + 1)) :
      let F (W : SourceWord → Raw) : Raw :=
        routeBSmearWord A c (fun w q a x =>
          allocate w W (fun K => sourceRGRawColorContraction g (k + 1) d K q a x))
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n (F U) (F V) := by
    intro F
    by_cases hd : n = d.external
    · subst n
      apply wordAllocate_smeared_tested_eq g d U V A c
      intro owner
      have hDegree (i : Fin (k + 1)) : 2 ≤ (d.family.words i).length := by
        rw [d.length]
        omega
      exact fieldAllocation_tested_eq_of_childTests D shells j H hs hρ d U V K hK hU hV owner A c
        (fun W hW i hi => hPos W hW _ _ hi (hDegree i) _ _ fun t => hA _)
        (fun i hi => hPrev _ _ hi (hDegree i) _ _ fun t => hA _)
    · intro φ hφ
      simp only [F, routeBSmearWord, allocate, sourceRGRawColorContraction_eq_zero_of_ne_degree
        g d _ _ _ hd, mul_zero, Finset.sum_const_zero, tsum_zero, zero_mul, summable_zero]
      exact ⟨fun _ => trivial, fun _ => trivial, trivial⟩
  refine orderedWord_tested_eq_of_relativeRootTests hCovU hCovV A (fun i => (hA i).1) c n _ _
    (hMass U (Set.mem_insert _ _)) (hMass V (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))) ?_
  intro i
  rcases i with u | (d | ⟨k,d⟩)
  · intro φ hφ
    apply hPrev _ _ (Nat.succ_pos m) hn A c hA φ
    intro t b
    filter_upwards [hφ t b] with z hz
    have hz' : momentumNorm (D.A (z.re,z.im)) ≤ 2 * infraredScale D.shell (j + 1) := hz
    have hScale : 0 ≤ infraredScale D.shell j :=
      div_nonneg D.shell.dStar.property.le (by positivity)
    change momentumNorm (D.A (z.re,z.im)) ≤ 2 * infraredScale D.shell j
    rw [infraredScale_succ] at hz'
    linarith
  · simpa only [orderedFieldRoot, allocate_one] using hColor d.datum
  · let C : ℂ := ((k + 2).factorial : ℂ)⁻¹
    let F (W : SourceWord → Raw) : SourceWord → Raw := fun w q a x =>
      allocate w W (fun K => sourceRGRawColorContraction g (k + 2) d K q a x)
    have hSmear (W : SourceWord → Raw) :
        routeBSmearWord A c (fun w q a x => C * F W w q a x) =
          fun q a x => C * routeBSmearWord A c (F W) q a x := by
      funext q a x
      simp only [routeBSmearWord, mul_left_comm (∏ i, A i _) C, tsum_mul_left]
    change RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) n
      (routeBSmearWord A c (fun w q a x => C * F U w q a x))
      (routeBSmearWord A c (fun w q a x => C * F V w q a x))
    rw [hSmear U, hSmear V]
    intro φ hφ
    obtain ⟨h1,h2,hEq⟩ := hColor d φ hφ
    simp only [mul_assoc, tsum_mul_left, ← Finset.mul_sum]
    exact ⟨fun a => (h1 a).mul_left C, fun a => (h2 a).mul_left C, congrArg (C * ·) hEq⟩

private theorem wordTest_of_eq_on_tuples {l n : ℕ} (R : ℝ) (S : Set ℂ)
    (U V : SourceWord → Raw) (A : Fin l → Pt → ℂ) (c : Fin l → Fin 3)
    (hWord : ∀ x : Fin l → Pt,
      U (List.ofFn (fun i => (x i,c i))) = V (List.ofFn (fun i => (x i,c i))))
    (hPos : Summable (fun z : (Fin l → Pt) × (Fin n → JetLeg × Pt) =>
      ‖(∏ t, A t (z.1 t)) * U (List.ofFn (fun t => (z.1 t,c t))) n
        (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) :
    RouteBTestedEq R S n (routeBSmearWord A c U) (routeBSmearWord A c V) := by
  have hEq : routeBSmearWord A c (U) = routeBSmearWord A c (V) := by
    funext q a x
    simp only [routeBSmearWord, hWord]
  intro φ hφ
  have hSum (a : Fin n → JetLeg) :
      Summable (fun x => routeBSmearWord A c (U) n a x *
        ∏ t, φ.jetValue t (a t) (x t)) := by
    let e (z : (Fin l → Pt) × (Fin n → Pt)) :=
      (z.1, fun i => (a i,z.2 i))
    have he' : Function.Injective e := by
      intro z y h
      exact Prod.ext (congrArg (fun v : (Fin l → Pt) × (Fin n → JetLeg × Pt) => v.1) h) (funext fun i => congrArg (fun v => (v.2 i).2) h)
    let f (z : (Fin l → Pt) × (Fin n → Pt)) :=
      (∏ t, A t (z.1 t)) * U (List.ofFn (fun t => (z.1 t,c t))) n a z.2
    have hF : Summable (fun z => ‖f z‖) :=
      (hPos.comp_injective he').congr (fun z => by
        change ‖(∏ t, A t (z.1 t)) * U (List.ofFn (fun t => (z.1 t,c t))) n
          (fun i => a i) (fun i => z.2 i)‖ = ‖f z‖
        rfl)
    have hSmear : Summable (fun x => ‖routeBSmearWord A c (U) n a x‖) := by
      refine hF.prod_symm.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
      exact norm_tsum_le_tsum_norm (hF.prod_symm.prod_factor x)
    let M := ∏ t, ∫ k, ‖((φ t (a t).1).jet (a t).2).density k‖
      ∂((φ t (a t).1).jet (a t).2).spectralMeasure
    apply Summable.of_norm
    refine (hSmear.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    rw [norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun t _ => ((φ t (a t).1).jet (a t).2).norm_value_le _)) (norm_nonneg _)
  exact ⟨hSum, hEq ▸ hSum, by rw [hEq]⟩

/-- The positive-shell prepared tests follow by shell induction from the
singleton tests and the absolute position and field-root masses. -/
private theorem preparedWord_tested_eq_of_singletonTests {G : KernelChart}
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    {κ ρ c₁ cΓ r : ℝ} (hρ : 0 < ρ)
    (H : ∀ j, SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : ∀ j, infraredScale D.shell j ≤ 1)
    (X : Item5PrescribedExpansion G)
    (K : ℕ → JetKernel D.shell.p)
    (hK : ∀ j, (K j).FiniteAt κ ρ (infraredScale D.shell j))
    (hPair : ∀ j U, orderedField (X.toPrimitive.paired j) U =
      orderedField (sourceRGPairing D shells j) U)
    (hOrd : ∀ j, X.toPrimitive.sourcePrepared j [] = (K j).value) :
    let P := X.toPrimitive.sourcePrepared
    let Q := X.withoutLocalMass.toPrimitive.sourcePrepared
    (∀ j, 0 < j → ∀ t : Fin 3, ∀ A : Pt → ℂ, RouteBBandProfile r A → ∀ n, 2 ≤ n →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) n
        (routeBSmear₁ A t (P j)) (routeBSmear₁ A t (Q j))) →
    (∀ j, 0 < j → ∀ W ∈ ({P j,Q j} : Set _), PhysicalT2SourceCovariant D.shell.p W) →
    (∀ j, 0 < j → ∀ W ∈ ({P j,Q j} : Set _), ∀ (l q : ℕ), 0 < l → 2 ≤ q →
      ∀ (A : Fin l → Pt → ℂ) (c : Fin l → Fin 3), (∀ i, RouteBBandProfile r (A i)) →
      Summable (fun z : (Fin l → Pt) × (Fin q → JetLeg × Pt) =>
        ‖(∏ t, A t (z.1 t)) * W (List.ofFn (fun t => (z.1 t,c t))) q
          (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) →
    (∀ j, 0 < j → ∀ W ∈ ({P j,Q j} : Set _), ∀ m n, 2 ≤ n →
      ∀ (c : Fin (m + 1) → Fin 3) (a : Fin n → JetLeg),
        Summable (fun q : (Fin m → Pt) × (OrderedFieldRoot × (Fin n → Pt)) =>
          ‖orderedFieldRoot (sourceRGPairing D shells j) W
            (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i,c i))) q.2.1 n a q.2.2‖)) →
    ∀ j, 0 < j → ∀ l n, 0 < l → 2 ≤ n →
      ∀ (A : Fin l → Pt → ℂ) (c : Fin l → Fin 3), (∀ i, RouteBBandProfile r (A i)) →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) n
        (routeBSmearWord A c (P j)) (routeBSmearWord A c (Q j)) := by
  intro P Q hSingle hCov hPos hRoots j hj
  have hPU (j : ℕ) : P j ∈ ({P j,Q j} : Set _) := Set.mem_insert _ _
  have hQU (j : ℕ) : Q j ∈ ({P j,Q j} : Set _) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hOne (j : ℕ) (hj : 0 < j) (n : ℕ) (hn : 2 ≤ n)
      (A : Fin 1 → Pt → ℂ) (c : Fin 1 → Fin 3) (hA : ∀ i, RouteBBandProfile r (A i)) :
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) n
        (routeBSmearWord A c (P j)) (routeBSmearWord A c (Q j)) := by
    have hRead (U : SourceWord → Raw) : routeBSmearWord A c U = routeBSmear₁ (A 0) (c 0) U := by
      funext q a x
      rw [routeBSmearWord, routeBSmear₁, ← (Equiv.funUnique (Fin 1) Pt).symm.tsum_eq]
      simp [List.ofFn_succ]
    rw [hRead, hRead]
    exact hSingle j hj (c 0) (A 0) (hA 0) n hn
  induction j, hj using Nat.le_induction with
  | base =>
    intro l n hl hn A c hA
    by_cases he : l = 1
    · subst l
      exact hOne 1 one_pos n hn A c hA
    have hWord (x : Fin l → Pt) : P 1 (List.ofFn (fun i => (x i,c i))) =
        Q 1 (List.ofFn (fun i => (x i,c i))) :=
      sourcePrepared_one_eq_of_two_le X _ (by rw [List.length_ofFn]; omega)
    exact wordTest_of_eq_on_tuples _ _ (P 1) (Q 1) A c hWord
      (hPos 1 one_pos _ (hPU 1) l n hl hn A c hA)
  | succ j hj ih =>
    intro l n hl hn A c hA
    by_cases h₁ : l = 1
    · subst l
      exact hOne (j + 1) (Nat.succ_pos j) n hn A c hA
    obtain ⟨m,rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    apply routeB_preparedWord_succ_of_orderedFieldTest X j m A c
    simp only [hPair j]
    exact orderedWord_outgoing_tested_eq D shells j (H j) (hs j) hρ
      (P j) (Q j) (K j) (hK j) (hOrd j)
      ((X.withoutLocalMass_ordinaryInputs j).2.trans (hOrd j))
      (hCov j hj _ (hPU j)) (hCov j hj _ (hQU j)) r A c hA n hn
      (hPos j hj) ih (fun W hW a => hRoots j hj W hW (m+1) n hn c a)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

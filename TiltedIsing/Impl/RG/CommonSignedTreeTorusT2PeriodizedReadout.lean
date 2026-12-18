-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2ReferenceReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SecondSource
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2TwoShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2ImageMass
import Mathlib.Tactic

/-! # Periodized source polynomials with the finite defects included -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Weak51
open scoped Topology

/-- Phased periodization of the complete ordered field tuple. Each
field has its own boundary character and its original jet multiplier. -/
@[expose] noncomputable def GridModes.periodizedSource {n : ℕ}
    (F : GridModes n) (j : ℕ) (K : Raw) : Algebra n :=
  letI sites := F.sites
  let M := Fin 4 × AddChar (Pt ⧸ F.period) ℂ
  let q (a : M) := finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor a.1,a.2)
  let ψ (a : M) := finiteVolumeBBFGridField F.period F.index a.1 a.2
  let row d (a : Fin d → M) (m : Fin d → JetMultiIndex) :=
    ∑ y : Fin d → Pt ⧸ F.period,
      finiteVolumeRelativePeriodization F.period (fun i => F.legBoundaryCharacter (a i).1)
        (K d (fun i => ((a i).1,m i))) y *
        ∏ i, finiteVolumeJetChargeCharacter (a i).1 (q (a i))
          (infraredTorusImageEquiv F.period (y i, 0))
  ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j))
    (∑ k ∈ Finset.range (2*n), ∑ a : Fin (k+2) → M,
      ((((k+2).factorial : ℂ)⁻¹ * ∑ m : Fin (k+2) → JetMultiIndex,
        row (k+2) a m * jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a)) •
        ExteriorAlgebra.ιMulti ℂ (k+2) (ψ ∘ a)))

/-- The sampling identity uses only the positive field degrees that
occur on the finite exterior grid. -/
theorem GridModes.source_eq_periodizedSource {n : ℕ}
    (F : GridModes n) (j : ℕ) (K : Raw)
    (hK : ∀ d (a : Fin (d+2) → JetLeg), Summable (fun x => ‖K (d+2) a x‖)) :
    F.source j K = F.periodizedSource j K := by
  letI _sites := F.sites
  let K' : Raw := fun n a x => if 2 ≤ n then K n a x else 0
  have h' (n : ℕ) (a : Fin n → JetLeg) : Summable (fun x => ‖K' n a x‖) := by
    by_cases h : 2 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
      simpa only [K', if_pos h] using hK k a
    · simp [K',h]
  have h := F.source_eq_periodizedRows j K' h'
  change F.source j K' = F.periodizedSource j K' at h
  simp only [GridModes.source, GridModes.periodizedSource, K', show ∀ k : ℕ, 2 ≤ k+2 by omega,
    ite_true] at h ⊢
  exact h

/-- The source polynomial assembled from periodized bulk fields and
relative source images. The ordered source slots are retained inside
the independent exterior coordinate. -/
@[expose] noncomputable def GridModes.periodizedSourceValue {n : ℕ}
    (F : GridModes n) (m j : ℕ) (S : Finset CoefficientRgEdge)
    (A : CoefficientRgFiniteSource S) (U : SourceWord → Raw) : Algebra n :=
  ∑ b : Finset (Fin (2*n)),
    (∑ k ∈ Finset.range m, ∑ e : Fin (k+1) → S, (∏ i, A (e i)) *
      ∑' v : (i : Fin k) → {a : CoefficientRgEdge //
        a.2 = (e i.succ).val.2 ∧ anchor a - anchor (e i.succ).val ∈ F.period},
        (monomialBasis n).coord b
          (F.periodizedSource j (U ((e 0).val :: List.ofFn (fun i => (v i).val))))) •
            (monomialBasis n) b

theorem GridModes.sourceValue_eq_periodizedSourceValue {n : ℕ}
    (F : GridModes n) (m j : ℕ) (S : Finset CoefficientRgEdge)
    (X : CoefficientRgFiniteSource S) (U : SourceWord → Raw)
    (hU : ∀ k < m, ∀ e : Fin (k+1) → S,
      let Y := (i : Fin k) → {a : CoefficientRgEdge //
        a.2 = (e i.succ).val.2 ∧ anchor a - anchor (e i.succ).val ∈ F.period}
      ∀ (y : Y) d (a : Fin (d+2) → JetLeg),
        Summable (fun x => ‖U ((e 0).val :: List.ofFn (fun i => (y i).val)) (d+2) a x‖)) :
    F.sourceValue m j S X U = F.periodizedSourceValue m j S X U := by
  have hrow (k : ℕ) (hk : k < m) (e : Fin (k+1) → S)
      (b : Finset (Fin (2*n))) :
      let Y := (i : Fin k) → {a : CoefficientRgEdge //
        a.2 = (e i.succ).val.2 ∧ anchor a - anchor (e i.succ).val ∈ F.period}
      let w (y : Y) := (e 0).val :: List.ofFn (fun i => (y i).val)
      (∑' y : Y, (monomialBasis n).coord b (F.source j (U (w y)))) =
        ∑' y : Y, (monomialBasis n).coord b (F.periodizedSource j (U (w y))) := by
    intro Y w
    exact tsum_congr (fun y => congrArg ((monomialBasis n).coord b)
      (F.source_eq_periodizedSource j (U (w y)) (hU k hk e y)))
  unfold GridModes.sourceValue GridModes.periodizedSourceValue
  refine Finset.sum_congr rfl (fun b _ => ?_)
  apply congrArg (fun v : ℂ => v • (monomialBasis n) b)
  refine Finset.sum_congr rfl (fun k hk => ?_)
  refine Finset.sum_congr rfl (fun e _ => ?_)
  exact congrArg ((∏ i, X (e i)) * ·) (hrow k (Finset.mem_range.mp hk) e b)

/-- Joint root and relative source-image summability implies the
absolute position premise of the periodized source polynomial. -/
theorem GridModes.orderedField_eq_periodizedSourceValue_of_rootMass
    {n : ℕ} {p : Fin 2 → ℝ × ℝ} (F : GridModes n)
    (m j : ℕ) (S : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource S)
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (hU : ∀ k < m, ∀ e : Fin (k+1) → S,
      let Y := (i : Fin k) → {a : CoefficientRgEdge //
        a.2 = (e i.succ).val.2 ∧ anchor a - anchor (e i.succ).val ∈ F.period}
      ∀ d (a : Fin (d+2) → JetLeg), Summable (fun u : (OrderedFieldRoot × Y) × (Fin (d+2) → Pt) =>
        ‖orderedFieldRoot g U ((e 0).val :: List.ofFn (fun i => (u.1.2 i).val)) u.1.1 (d+2) a u.2‖)) :
    F.sourceValue m j S X (orderedField g U) =
      F.periodizedSourceValue m j S X (orderedField g U) := by
  apply F.sourceValue_eq_periodizedSourceValue
  intro k hk e Y y d a
  let J := Fin (d+2) → Pt
  let R (u : J × OrderedFieldRoot) : (OrderedFieldRoot × Y) × J := ((u.2,y),u.1)
  have hR : Function.Injective R := by
    intro u v h
    exact Prod.ext (congrArg Prod.snd h) (congrArg (fun z => z.1.1) h)
  have h := (hU k hk e d a).comp_injective hR
  let w := (e 0).val :: List.ofFn (fun i => (y i).val)
  let f (x : J) (i : OrderedFieldRoot) := orderedFieldRoot g U w i (d+2) a x
  have hS := (summable_prod_of_nonneg (fun z : J × OrderedFieldRoot =>
    norm_nonneg (f z.1 z.2))).mp h
  apply hS.2.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  rw [orderedField_eq_tsum_roots_of_summable g U w (d+2) a x (hS.1 x)]
  exact norm_tsum_le_tsum_norm (hS.1 x)

/-- Both physical ordered readouts use the phased bulk periodization
and the finite defect on the torus. The first defect is transported
with the first retained projection and the field map before the
second finite contraction. -/
theorem physicalT2_periodizedOrderedCoordinates_of_rootMass {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (R : PosWord → Raw)
    {E : Finset CoefficientRgEdge} (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    {m : ℕ} (word : Fin m → E) (I : Finset (Fin (2*G.modes))) :
    let C := physicalKernelChart A false
    let D := physicalNativeShellChart A
    let F := physicalKernelGrid G A
    let v := jetFlowLocalEncode (V.localReadout (infraredScale C.shell 0))
    let u := PhysicalT2BulkHistory.state A V
    let carry := C.measuredSource u R (fun _ _ _ => 0)
    let U j := C.sourceInput (u j) (carry j).1 (carry j).2
    let B j X := F.bulk (j+1) (PhysicalT2BulkHistory.raw A V j) +
      F.periodizedSourceValue m (j+1) E X (orderedField (C.pair (u j).1) (U j))
    let P := ExteriorAlgebra.map (G.projection D 1)
    let aug := grassmannScalarPart G.modes
    let conn Y := finiteVolumeConnectedInteraction ((aug Y)⁻¹ • Y)
    let δ X := F.defects C m V (fun _ => v) R (fun _ _ _ _ => 0) X (conn (Z X)) 1
    let Y X := physicalTorusFirstShellMoment G A v (Z X)
    let z := KernelChart.z (u 1).1
    let t := (1+z)^(-(1/2 : ℂ))
    let a i := -z * linearDispersion A.shell (G.grid i).1
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist D) (G.grid i))
    let S := ExteriorAlgebra.map (diracScalarGeneratorMap t id id)
    let J := bilinearForm G.modes (Matrix.diagonal a)
    let K := physicalTorusGridMatrix G A 1 (u 1).1
    let Bpre X := S (P (B 0 X) + J)
    let ρ X := S (P (δ X))
    let step W := finiteOutput K LinearMap.id (G.projection D 2) W
    let Δ X := ((step (Bpre X + ρ X)).1 - (step (Bpre X)).1) +
      ((step (Bpre X)).1 - B 1 X)
    let M X := finiteVolumeShellMoment K LinearMap.id (G.projection D 2)
      (S (Y X * bilinearExp G.modes (Matrix.diagonal a)))
    (∀ j < 2, ∀ k < m, ∀ e : Fin (k+1) → E,
      let Images := (i : Fin k) → {f : CoefficientRgEdge //
        f.2 = (e i.succ).val.2 ∧ anchor f - anchor (e i.succ).val ∈ F.period}
      ∀ d (a : Fin (d+2) → JetLeg), Summable
        (fun w : (OrderedFieldRoot × Images) × (Fin (d+2) → Pt) =>
          ‖orderedFieldRoot (C.pair (u j).1) (U j)
            ((e 0).val :: List.ofFn (fun i => (w.1.2 i).val)) w.1.1 (d+2) a w.2‖)) →
    (∀ᶠ X in 𝓝 0, GrassmannEven (Z X) ∧ aug (Z X) ≠ 0 ∧ aug (Y X) ≠ 0) →
    (coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I
      (P (B 0 X + δ X))) word =
      coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I (conn (Y X))) word) ∧
    (coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I (B 1 X + Δ X)) word =
      coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I (conn (M X))) word) := by
  intro C D F v u carry U B P aug conn δ Y z t a S J K Bpre ρ step Δ M hMass hVac
  let rawB j X := F.bulk (j+1) (PhysicalT2BulkHistory.raw A V j) +
    F.sourceValue m (j+1) E X (orderedField (C.pair (u j).1) (U j))
  have h (j : ℕ) (hj : j < 2) : rawB j = B j := by
    funext X
    unfold rawB B
    rw [F.orderedField_eq_periodizedSourceValue_of_rootMass m (j+1) E X
      (C.pair (u j).1) (U j) (hMass j hj)]
  have hFirst := physicalT2_firstOrderedCoordinate_of_uvVacuum G A V R Z
    (hVac.mono fun _ hX => ⟨hX.1,hX.2.1⟩) word I
  have hSecond := (physicalT2_secondOrderedCoordinate_of_vacua G A V R Z word I hVac).2
  constructor
  · change coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I
      (P (rawB 0 X + δ X))) word = _ at hFirst
    rwa [← h 0 (by decide)]
  · change coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I
      (rawB 1 X + (((step (S (P (rawB 0 X) + J) + ρ X)).1 -
        (step (S (P (rawB 0 X) + J))).1) +
        ((step (S (P (rawB 0 X) + J))).1 - rawB 1 X)))) word = _ at hSecond
    rw [h 0 (by decide),h 1 (by decide)] at hSecond
    exact hSecond

end TiltedIsing.Impl.RG.Packet3

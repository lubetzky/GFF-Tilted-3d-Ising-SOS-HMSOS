-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunCountableOccurrenceRows
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunGroupOccurrenceSums
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunPlaneGroupOccurrence
import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
import Mathlib.Tactic

/-! # Group the native integer-coordinate running-vacuum rows

The native running-vacuum expansion has countable rows indexed by its Taylor/Wick datum and
integer relative displacement. Given its absolute mass and pointwise Taylor sums, this adapter
constructs the lattice scalar group and calibrates its Fourier readout to `T.shellPair`.
The analytic and absolute-mass estimates that produce those two inputs are separate (§5.5.1 [`sec:bulk-sources`]; §5.7.1 [`sec:sharp-source-flow`]; lattice-row-support, Block A).
-/

@[expose] public section

open MeasureTheory
open Filter Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "Z" => ℤ × ℤ
local notation "Colour" => (Fin 2 → Fin 3)
local notation "Idx" => SourceRGRunningVacuumIndex
local notation "P" => ReferenceSamplingPlane
local notation "PlaneY" => ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)
local notation "Occ" => SelectedP180ShapeHistory

private theorem countableSourceRGVacuumColorDatum (r : ℕ) :
    Countable (SourceRGVacuumColorDatum r) := by
  classical
  let Code : Type := Σ degree : Fin r → ℕ,
    Σ retained : Fin r → ℕ,
      JetKernelOneStepSelections (fun i => degree i + 2) retained ×
        ((i : Fin r) → Fin (degree i + 2) → Bool)
  let encode (d : SourceRGVacuumColorDatum r) : Code :=
    ⟨d.degree, d.retained, d.selection, d.color⟩
  have hCode : Countable Code := by
    dsimp [Code]
    letI : ∀ degree : Fin r → ℕ, ∀ retained : Fin r → ℕ,
        Countable (JetKernelOneStepSelections (fun i => degree i + 2) retained ×
          ((i : Fin r) → Fin (degree i + 2) → Bool)) := by
      intro degree retained
      infer_instance
    letI : ∀ degree : Fin r → ℕ,
        Countable (Σ retained : Fin r → ℕ,
          JetKernelOneStepSelections (fun i => degree i + 2) retained ×
            ((i : Fin r) → Fin (degree i + 2) → Bool)) := by
      intro degree
      infer_instance
    infer_instance
  have hinj : Function.Injective encode := by
    intro a b h
    cases a with
    | mk hapos adegree aretained aselection acolor abalanced avacuum aeven =>
      cases b with
      | mk hbpos bdegree bretained bselection bcolor bbalanced bvacuum beven =>
        change (⟨adegree, ⟨aretained, (aselection, acolor)⟩⟩ : Code) =
          ⟨bdegree, ⟨bretained, (bselection, bcolor)⟩⟩ at h
        rcases Sigma.mk.inj_iff.mp h with ⟨rfl, htail⟩
        have htailEq :
            (⟨aretained, (aselection, acolor)⟩ :
              Σ retained : Fin r → ℕ,
                JetKernelOneStepSelections (fun i => adegree i + 2) retained ×
                  ((i : Fin r) → Fin (adegree i + 2) → Bool)) =
            ⟨bretained, (bselection, bcolor)⟩ := eq_of_heq htail
        rcases Sigma.mk.inj_iff.mp htailEq with ⟨rfl, hdata⟩
        have hdataEq : (aselection, acolor) = (bselection, bcolor) := eq_of_heq hdata
        rcases Prod.mk.inj hdataEq with ⟨rfl, rfl⟩
        rfl
  exact hinj.countable

private theorem countableSourceRGRunningVacuumIndex : Countable Idx := by
  classical
  haveI : ∀ r, Countable (SourceRGVacuumColorDatum (r + 1)) :=
    fun r => countableSourceRGVacuumColorDatum (r + 1)
  haveI : ∀ r (d : SourceRGVacuumColorDatum (r + 1)),
      Countable ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty) := by
    intro r d
    infer_instance
  change Countable
    (Σ r : ℕ, Σ d : SourceRGVacuumColorDatum (r + 1),
      Σ _ : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
        Fin (firstTreeRoleCount (jetKernelOneStepInputRole d.selection
          (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack +
          firstTreeRoleCount (jetKernelOneStepInputRole d.selection
            (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack) →
          JetLeg × Z)
  infer_instance

private theorem p180CountMeasureVariationMass {I X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (a : I → X → ℂ)
    (hJoint : Summable fun p : I × X => ‖a p.1 p.2‖) :
    (∑' u, (Measure.count.withDensityᵥ (a u)).variation Set.univ) ≠ ⊤ := by
  have hMass : (∑' p : I × X, ‖a p.1 p.2‖ₑ) ≠ ⊤ := by
    simpa only [← ofReal_norm] using hJoint.tsum_ofReal_ne_top
  have hRow (u : I) : (Measure.count.withDensityᵥ (a u)).variation Set.univ ≤
      ∑' z : X, ‖a u z‖ₑ := by
    calc
      _ ≤ (Measure.count.withDensity (fun z : X => ‖a u z‖ₑ)) Set.univ :=
        referencePlanar_variation_withDensityᵥ_le Measure.count (a u) Set.univ
      _ = ∑' z : X, ‖a u z‖ₑ := by
        rw [MeasureTheory.withDensity_apply (fun z => ‖a u z‖ₑ) MeasurableSet.univ,
          Measure.restrict_univ,
          lintegral_count]
  have hsum : (∑' u, (Measure.count.withDensityᵥ (a u)).variation Set.univ) ≤
      ∑' p : I × X, ‖a p.1 p.2‖ₑ := by
    calc
      _ ≤ ∑' u, ∑' z : X, ‖a u z‖ₑ := ENNReal.tsum_le_tsum hRow
      _ = ∑' p : I × X, ‖a p.1 p.2‖ₑ := by rw [← ENNReal.tsum_prod]
  exact ne_top_of_le_ne_top hMass hsum

/-- The count-measure row for one native running-vacuum occurrence and ordered colour pair. -/
def p180NativeOccurrenceMeasure {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (u : Idx) (c : Colour) :
    ComplexMeasure Z :=
  Measure.count.withDensityᵥ (p180NativeDensity T j u c)

/-- Absolute summability over the native occurrence index and integer displacement makes the
family of count-measure occurrence rows have finite total variation. -/
theorem p180NativeOccurrenceVariationMass_of_jointMajorant
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (c : Colour)
    (hJoint : Summable fun p : Idx × Z => ‖p180NativeDensity T j p.1 c p.2‖) :
    (∑' u, (p180NativeOccurrenceMeasure T j u c).variation Set.univ) ≠ ⊤ := by
  exact p180CountMeasureVariationMass
    (fun u z => p180NativeDensity T j u c z) hJoint

/-- Construct the actual lattice scalar group from the native integer-coordinate expansion.
The occurrence labels remain the native running-vacuum indices; no continuous-coordinate plane
row is projected onto the integer chart. -/
theorem p180NativeLatticeGroups_of_jointRows
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (hJoint : ∀ c : Colour,
      Summable fun p : Idx × Z => ‖p180NativeDensity T j p.1 c p.2‖)
    (hRows : ∀ c : Colour, ∀ z : Z,
      HasSum (fun u : Idx => p180NativeDensity T j u c z)
        (T.shellPair j ![(z, c 0), (0, c 1)] / 2)) :
    ∃ G : Packet9ScalarGroups 1 Z, G.count = 1 ∧
      G.position = packet9ScalarLatticePosition ∧
      (∀ c : Colour, ∀ k : ReferenceSamplingPlane,
        pairGroupHasSum G c k
          (latticeMultiplier (fun z : Z => T.shellPair j ![(z, c 0), (0, c 1)]) k) 0) ∧
      ∀ t : Fin G.count, ∀ c : Colour, ∀ k : ReferenceSamplingPlane,
        HasSum (fun u : Idx => p180Read G.position
          (p180NativeOccurrenceMeasure T j u c) k)
          (pairRowFourier G c t k) := by
  classical
  letI : Countable Idx := countableSourceRGRunningVacuumIndex
  let μ : Idx → Colour → ComplexMeasure Z := p180NativeOccurrenceMeasure T j
  let f : Colour → Z → ℂ := fun c z => T.shellPair j ![(z, c 0), (0, c 1)]
  have hRows' : ∀ c z, HasSum (fun u : Idx => p180NativeDensity T j u c z) (f c z / 2) := by
    intro c z
    simpa only [f] using hRows c z
  obtain ⟨R, hDensity, hCount, hSetwise, hFourier⟩ :=
    p180CountableGroups_of_variation (n := 1) (pos := packet9ScalarLatticePosition)
      (hp := measurable_of_countable _) (μ := fun _ u c => μ u c)
      (fun t c => by
        have ht : t = 0 := Fin.eq_zero t
        subst t
        exact p180NativeOccurrenceVariationMass_of_jointMajorant T j c (hJoint c))
  let G : Packet9ScalarGroups 1 Z := p180Groups packet9ScalarLatticePosition
    (measurable_of_countable _) R
  let A : Colour → ComplexMeasure Z := fun c =>
    Measure.count.withDensityᵥ (fun z => f c z / 2)
  have hRowsAll (c : Colour) := p180CountRows_of_joint
    (fun u z => p180NativeDensity T j u c z) (f c) (hJoint c) (hRows' c)
  have hIntegrable (c : Colour) : Integrable (fun z : Z => f c z / 2) Measure.count := by
    have h := (hRowsAll c).2.1
    simpa only [f] using h.div_const (2 : ℂ)
  have hFinite (c : Colour) : IsFiniteMeasure (A c).variation := by
    have hBound : (A c).variation Set.univ < ⊤ := by
      calc
        _ ≤ (Measure.count.withDensity (fun z : Z => ‖f c z / 2‖ₑ)) Set.univ :=
          referencePlanar_variation_withDensityᵥ_le Measure.count (fun z => f c z / 2)
            Set.univ
        _ = ∫⁻ z : Z, ‖f c z / 2‖ₑ ∂Measure.count := by
          rw [MeasureTheory.withDensity_apply (fun z => ‖f c z / 2‖ₑ)
            MeasurableSet.univ, Measure.restrict_univ]
        _ < ⊤ := (hIntegrable c).2
    exact ⟨hBound⟩
  refine ⟨G, rfl, rfl, ?_, ?_⟩
  · intro c k
    have hPart (t : Fin 1) :
        HasSum (fun u : Idx => p180Read G.position
          (p180CountablePart (fun _ _ => (0 : Fin 1)) (fun u c => μ u c) t u c) k)
          (pairRowFourier G c t k) := by
      have ht : t = 0 := Fin.eq_zero t
      subst t
      simpa [G, p180Groups, p180CountablePart, μ] using hFourier k 0 c
    have hSet (S : Set Z) (hS : MeasurableSet S) :
        HasSum (fun u : Idx => μ u c S) (A c S - (0 : ComplexMeasure Z) S) := by
      have h := (hRowsAll c).2.2.1 S
      simpa [μ, A, p180NativeOccurrenceMeasure] using h
    letI : IsFiniteMeasure (A c).variation := hFinite c
    letI : IsFiniteMeasure (0 : ComplexMeasure Z).variation := by
      constructor
      rw [VectorMeasure.variation_zero]
      simp
    have hPair := p180CountablePartitionCalibration_of_setwise G
      (fun _ _ => (0 : Fin 1)) (fun u col => μ u col) c
      (p180NativeOccurrenceVariationMass_of_jointMajorant T j c (hJoint c))
      (A c) 0 hSet k hPart
    have hRead : p180Read G.position (A c) k = latticeMultiplier (f c) k := by
      simpa only [A, f, G, p180Groups] using
        p180Read_lattice_of_integrable (f c) ((hRowsAll c).2.1) k
    have hReadZero : p180Read G.position (0 : ComplexMeasure Z) k = 0 := by
      simp [p180Read]
    simpa only [f, hRead, hReadZero] using hPair
  · intro t c k
    have ht : t = (0 : Fin 1) := by
      change t = (0 : Fin 1)
      exact Fin.eq_zero t
    subst t
    simpa [G, p180Groups, μ, p180NativeOccurrenceMeasure] using
      hFourier k (0 : Fin 1) c

/-- Feed the native integer-coordinate lattice occurrence rows and the selected plane occurrence
rows into the global same-cut centered telescope. The plane occurrence identities and the four
shell/local calibrations remain explicit inputs (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; 
per-group-occurrence Block A). -/
theorem selectedP180CenteredDifference_of_nativeLatticeRows
    {J XP : Type} [MeasurableSpace XP] [AddZeroClass XP] [Countable J]
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (hJoint : ∀ c : Colour,
      Summable fun p : Idx × Z => ‖p180NativeDensity T j p.1 c p.2‖)
    (hRows : ∀ c : Colour, ∀ z : Z,
      HasSum (fun u : Idx => p180NativeDensity T j u c z)
        (T.shellPair j ![(z, c 0), (0, c 1)] / 2))
    (gPlane : Packet9ScalarGroups 1 XP)
    (L Psh Llocal Plocal : ReferenceSamplingPlane → ℂ)
    (Prow : Fin gPlane.count → J → Colour → ReferenceSamplingPlane → ℂ)
    (Pfull Ppure : Colour → ReferenceSamplingPlane → ℂ)
    (q : ReferenceSamplingPlane) (E : ℂ)
    (hProw : ∀ k t col, HasSum (fun o : J => Prow t o col k)
      (pairRowFourier gPlane col t k))
    (hPgroup : ∀ k col, pairGroupHasSum gPlane col k
      (Pfull col k) (Ppure col k))
    (hLcal : ∀ k, ∑ col : Colour,
      (latticeMultiplier (fun z : Z => T.shellPair j ![(z, col 0), (0, col 1)]) k - 0) =
        L k - Llocal k)
    (hPcal : ∀ k, ∑ col : Colour, (Pfull col k - Ppure col k) = Psh k - Plocal k)
    (hselected : Psh q = E) (hlocal : ∀ k, Llocal k = Plocal k) :
    ∃ G : Packet9ScalarGroups 1 Z, G.count = 1 ∧
      (L q - E) - (L 0 - Psh 0) =
        (tsum (fun a : SelectedP180GroupColourIndex G.count Idx =>
          p180Read G.position
            (p180NativeOccurrenceMeasure T j a.2.2 a.1) q -
          p180Read G.position
            (p180NativeOccurrenceMeasure T j a.2.2 a.1) 0)) -
        (tsum (fun a : SelectedP180GroupColourIndex gPlane.count J =>
          Prow a.2.1 a.2.2 a.1 q - Prow a.2.1 a.2.2 a.1 0)) := by
  classical
  letI : Countable Idx := countableSourceRGRunningVacuumIndex
  obtain ⟨G, hCount, hPosition, hLgroup, hNativeRows⟩ :=
    p180NativeLatticeGroups_of_jointRows T j hJoint hRows
  let Lrow : Fin G.count → Idx → Colour → ReferenceSamplingPlane → ℂ :=
    fun _ u col k => p180Read G.position (p180NativeOccurrenceMeasure T j u col) k
  have hLrow : ∀ k t col,
      HasSum (fun o : Idx => Lrow t o col k) (pairRowFourier G col t k) := by
    intro k t col
    simpa only [Lrow] using hNativeRows t col k
  have hGroup : ∀ k col, pairGroupHasSum G col k
      (latticeMultiplier (fun z : Z => T.shellPair j ![(z, col 0), (0, col 1)]) k) 0 :=
    fun k col => hLgroup col k
  refine ⟨G, hCount, ?_⟩
  exact selectedP180CenteredDifference_of_pairGroupOccurrenceRows
    G gPlane L Psh Llocal Plocal Lrow Prow
    (fun col k => latticeMultiplier
      (fun z : Z => T.shellPair j ![(z, col 0), (0, col 1)]) k)
    (fun _ _ => 0) Pfull Ppure q E hLrow hProw hGroup hPgroup hLcal hPcal
    hselected hlocal

/-- Keep the plane Block A occurrence Fourier sums together with its grouped calibration, so the
selected plane rows can feed the global same-cut telescope. -/
theorem selectedPlaneOccurrenceGroups_with_rows_of_inputs
    [MeasurableSingletonClass P] [MeasurableAdd₂ P]
    (D : AdaptedInfraredCutoffData) (g : ℝ) (V : PlaneContract.State) (j : ℕ)
    (hStep : PlaneContract.setwiseStep D g V)
    (C : Occ → Colour → ComplexMeasure PlaneY) (Pure : Colour → ComplexMeasure PlaneY)
    (cut : ℕ → Finset SelectedP180ScalarShape) (hcut : Tendsto cut atTop atTop)
    (hFullMass : p180OccurrenceFamilyVariationMassFinite
      (selectedPlaneRunOccurrenceMeasure D g V j))
    (hPureMass : p180OccurrenceFamilyVariationMassFinite C)
    (hPureFinite : ∀ col, IsFiniteMeasure ((
      (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
        (Pure col).map (PlaneContract.displacement D)).variation))
    (hPureSetwise : ∀ col S, MeasurableSet S →
      HasSum (fun o : Occ => C o col S) (Pure col S))
    (hFullFinite : ∀ col, IsFiniteMeasure ((
      (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
        ((V j 0 2 Fin.elim0 col).map (PlaneContract.displacement D))).variation)) :
    ∃ G : Packet9ScalarGroups 1 P, ∃ hCount : G.count = 1,
      (∀ k col, pairGroupHasSum G col k
        (p180Read id ((((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
          ((V j 0 2 Fin.elim0 col).map (PlaneContract.displacement D))) k)
        (p180Read id ((((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
          ((Pure col).map (PlaneContract.displacement D))) k)) ∧
      ∀ k (t : Fin G.count) col, HasSum (fun o : Occ => p180Read id
        (p180Part (fun _ _ => (0 : Fin 1))
          (p180Marked (PlaneContract.displacement D)
            (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2)
              (selectedPlaneRunOccurrenceMeasure D g V j) C)
          (Fin.cast hCount t) o col) k)
        (pairRowFourier G col t k) := by
  let π : PlaneY → P := PlaneContract.displacement D
  let b : ℂ := (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2)
  let A : Occ → Colour → ComplexMeasure PlaneY := selectedPlaneRunOccurrenceMeasure D g V j
  let M : Colour → ComplexMeasure P := fun col =>
    b • ((V j 0 2 Fin.elim0 col).map π)
  let N : Colour → ComplexMeasure P := fun col => b • ((Pure col).map π)
  have hπ : Measurable π :=
    (PlaneContract.physical D).continuous.measurable.comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hLa : ∀ col S, MeasurableSet S → Tendsto
      (fun m => b * ∑ d ∈ cut m,
        (∑ H : SelectedP180WickOccurrence d, A ⟨d, H⟩ col) (π ⁻¹' S))
      atTop (𝓝 (M col S)) := by
    intro col S hS
    simpa only [A, selectedPlaneRunOccurrenceMeasure, M, FunLike.coe_sum,
      Finset.sum_apply] using
      selectedPlaneFullShapeLimits_of_step D g V j π b hπ cut hcut hStep col S hS
  have hLc : ∀ col S, MeasurableSet S → Tendsto
      (fun m => b * ∑ d ∈ cut m,
        (∑ H : SelectedP180WickOccurrence d, C ⟨d, H⟩ col) (π ⁻¹' S))
      atTop (𝓝 (N col S)) := by
    intro col S hS
    simpa only [N, FunLike.coe_sum, Finset.sum_apply] using
      selectedPlanePureShapeLimits_of_setwise C Pure π b hπ cut hcut hPureSetwise col S hS
  obtain ⟨R, hDensity, hCount, hSetwise, hFourier, hPair⟩ :=
    p180Shell_of_shapeLimits (pos := id) (hp := measurable_id)
      (τ := fun _ _ => (0 : Fin 1)) (π := π) (hπ := hπ) (b := b)
      (A := A) (C := C) (M := M) (N := N)
      (hM := hFullFinite) (hN := hPureFinite) (ha := hFullMass) (hc := hPureMass)
      (cut := cut) (hex := hcut) (la := hLa) (lc := hLc)
  let G : Packet9ScalarGroups 1 P := p180Groups id measurable_id R
  let hCountG : G.count = 1 := rfl
  refine ⟨G, hCountG, ?_, ?_⟩
  · intro k col
    simpa only [G, p180Groups, M, N, π, b] using hPair k col
  · intro k t col
    let t₀ : Fin 1 := Fin.cast hCountG t
    have hcast : Fin.cast hCountG.symm t₀ = t := by
      apply Fin.ext
      simp [t₀]
    have hF : HasSum (fun o : Occ => p180Read id
        (p180Part (fun _ _ => (0 : Fin 1))
          (p180Marked π b A C) t₀ o col) k)
        (pairRowFourier G col (Fin.cast hCountG.symm t₀) k) := by
      simpa [G, p180Groups, π, b, A, hCountG, p180Marked, p180Part, t₀] using
        hFourier k t₀ col
    simpa [π, b, A, selectedPlaneRunOccurrenceMeasure, t₀, hcast] using hF

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

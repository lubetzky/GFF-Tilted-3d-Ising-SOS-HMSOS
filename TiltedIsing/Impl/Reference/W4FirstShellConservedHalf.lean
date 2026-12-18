-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf
public import TiltedIsing.Impl.Reference.NativeCoefficientPlateau
public import TiltedIsing.Impl.Reference.PlaneLabelSum
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.RG.ReferencePlanarGMT20Momentum
import Mathlib.Tactic

/-! # The conserved half of the first-shell signed sums

The conserved half is the plane label-sum invariant at depth one on the closed adapted disc of
radius `2 * infraredScale D.shell 1`, which is the radius of the receiving mask of depth one. -/

public section

open Filter MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3

/-- A retained `φ` generator of a coordinate invariant under the receiving mask of depth `j` has its
mode in the low shell. -/
theorem retained_mode_mem_lowShell (c L : ℝ) (j : ℕ) (u : Finset (Fin (4 * irDim c L)))
    (hMask : ∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L j Z) =
      (basis _).coord u Z)
    (a : Fin (irDim c L)) (p : Bool) (h : phiIdx a p ∈ u) : a ∈ lowShellModes c L j := by
  classical
  have h1 := hMask (basis (irDim c L) u)
  have hQ : nativeReceivingLowModeProjection c L j = torus (fun i : Fin (4 * irDim c L) =>
      if (⟨(if i.val < 2 * irDim c L then i.val else i.val - 2 * irDim c L) / 2, by
        have hi := i.isLt
        split_ifs <;> omega⟩ : Fin (irDim c L)) ∈ lowShellModes c L j then (1 : ℂ) else 0) := rfl
  rw [hQ, torus_basis, map_smul, coord_basis, if_pos rfl, smul_eq_mul, mul_one] at h1
  have hprod := Finset.prod_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero) (phiIdx a p) h
  by_contra hnot
  apply hprod
  have : (⟨(if (phiIdx a p).val < 2 * irDim c L then (phiIdx a p).val
      else (phiIdx a p).val - 2 * irDim c L) / 2, by
        have hi := (phiIdx a p).isLt
        split_ifs <;> omega⟩ : Fin (irDim c L)) = a := by
    apply Fin.ext
    have := a.isLt
    cases p <;> simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] <;>
      rw [if_pos (by omega)] <;> omega
  rw [this, if_neg hnot]

/-- Copy of the private chart-inverse norm identity of `NativeCoefficientPlateau`. -/
theorem retained_chartInv_momentumNorm (G : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    let P := packet7C3Parameters G
    planeNorm (P.chartInv q) = momentumNorm (G.A q) / P.sqrtDisc := by
  intro P
  let D := referenceLatticeOriented G
  let A := referenceLatticeOrientedMatrix G
  have hD : momentumNorm (D.A q) = momentumNorm (G.A q) := by
    unfold D referenceLatticeOriented
    split_ifs
    · rfl
    · exact momentumNorm_referenceLatticeReflection _
  rw [referencePlanar_gmt20_chartInv_norm, ← hD, ← referenceLatticeAdaptedMatrix_apply D]
  congr 1
  change momentumNorm (-(A 1 0) * q.1 - A 1 1 * q.2, A 0 0 * q.1 + A 0 1 * q.2) =
    momentumNorm (referenceLatticeMatrixApply A q)
  simp only [momentumNorm, referenceLatticeMatrixApply]
  congr 1
  ring

/-- A mode retained by the receiving mask of depth `j` has adapted momentum norm at most
`2 * infraredScale G.shell j`, on the closed disc. -/
theorem retained_mode_adaptedNorm_le (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ)
    (i : Fin (irDim (packet7InitialRadius G) L))
    (hi : i ∈ lowShellModes (packet7InitialRadius G) L j) :
    momentumNorm (G.A ((packet7C3Parameters G).modeMomentum L
      ((irEquiv (packet7InitialRadius G) L).symm i).1.val)) ≤ 2 * infraredScale G.shell j := by
  let P := packet7C3Parameters G
  let k := ((irEquiv (packet7InitialRadius G) L).symm i).1.val
  have hlow : planeNorm (adaptedMode L k) ≤ packet7InitialRadius G / 2 ^ j := by
    simpa only [lowShellModes, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hRadius : (packet7InitialRadius G / 2 ^ j) * P.sqrtDisc = 2 * infraredScale G.shell j := by
    unfold packet7InitialRadius infraredScale
    rw [← packet7C3_discriminant_eq G]
    change (2 * G.shell.dStar.val / P.sqrtDisc / 2 ^ j) * P.sqrtDisc =
      2 * (G.shell.dStar.val / 2 ^ j)
    field_simp [P.sqrtDisc_pos.ne']
  rw [← hRadius, ← div_le_iff₀ P.sqrtDisc_pos, ← retained_chartInv_momentumNorm,
    P.chartInv_modeMomentum]
  exact hlow

/-- Every retained mode of the receiving mask of depth one has quasi-momentum in the closed 
plateau of depth one. -/
theorem firstShellRetainedMomentaBound_jet (G : AdaptedInfraredCutoffData) :
    FirstShellRetainedMomentaBound G (jetEnlargedSamplingRadius G 1) := by
  unfold FirstShellRetainedMomentaBound
  refine Filter.Eventually.of_forall fun L hT n u hn i p hu hMask k => ?_
  have hmem : phiIdx (i k) (p k) ∈ u := by
    rw [← hu k]
    exact Finset.orderEmbOfFin_mem u hn k
  exact packet7C3NativeLowMode_mem_samplingPlateau G 1 L (i k)
    (retained_mode_mem_lowShell _ L 1 u hMask (i k) (p k) hmem)

/-- The plane leaf symbol invariant on the closed adapted disc of radius `2 * infraredScale D.shell j`:
the label-sum form of the symbol of a kernel at conserved physical momenta. -/
@[expose] def PlaneLeafSymbolInvClosed (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ) (j : ℕ) (c : ℕ → ℂ)
    (K : JetKernel D.shell.p) : Prop :=
  ∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
    (∀ i, momentumNorm (D.A (p i)) ≤ 2 * infraredScale D.shell j) →
    (∑ i, infraredPhysicalMomenta D.shell.p β p i) = 0 →
    HasSum (fun ℓ : I => c (d + 2) * planeLabelTerm D deg col dirs U (d + 2) ℓ β p)
      (K.symbol (d + 1) β p)

/-- The closed-disc invariant implies the strict one. -/
theorem PlaneLeafSymbolInvClosed.planeLeafSymbolInv {D : AdaptedInfraredCutoffData} {I : Type*}
    {deg : I → ℕ} {col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool}
    {dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2)}
    {U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ} {j : ℕ} {c : ℕ → ℂ}
    {K : JetKernel D.shell.p} (h : PlaneLeafSymbolInvClosed D deg col dirs U j c K) :
    PlaneLeafSymbolInv D deg col dirs U j c K :=
  fun d β p hp hc => h d β p (fun i => (hp i).le) hc

/-- The conserved half of the signed sums follows from the closed-disc plane invariant of depth
one. -/
theorem firstShellConservedSums_of_symbolInvClosed
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p)
    (hInv : PlaneLeafSymbolInvClosed G ((nativePositionTrackLabels B 1).2.degree 0)
      ((nativePositionTrackLabels B 1).2.colors 0) ((nativePositionTrackLabels B 1).2.directions 0)
      (V 0) 1 (fun n => (packet7C3SeedPhysicalFactor G n : ℂ)) K) :
    FirstShellConservedSums B G V K := by
  unfold FirstShellConservedSums
  refine Filter.Eventually.of_forall fun L hT n u hn i p hu hMask hS hn' => ?_
  let m := fun k => (irEquiv (packet7InitialRadius G) L).symm (i k)
  let α := fun k => packet7C3SeedJetLabel G (m k).2 (p k)
  let q := fun k => packet7C3NativeModeMomentum G L (α k, (m k).1)
  have hlow : ∀ k, i k ∈ lowShellModes (packet7InitialRadius G) L 1 := fun k =>
    retained_mode_mem_lowShell _ L 1 u hMask (i k) (p k) (by
      rw [← hu k]
      exact Finset.orderEmbOfFin_mem u hn k)
  have hreg : ∀ k, momentumNorm (G.A (q k)) ≤ 2 * infraredScale G.shell 1 := fun k =>
    retained_mode_adaptedNorm_le G 1 L (i k) (hlow k)
  have hcons : ∑ k, infraredPhysicalMomenta G.shell.p α q k = 0 := by
    rw [infraredPhysicalMomenta_sum_of_neutral G.shell.p α q hn']
    exact (retained_signedMomentum_zero_iff G L (fun k => (m k).1.val) (fun k => (m k).2) p).mp hS
  exact hInv n α q hreg hcons

/-- The signed sums of the first plane successor follow from the closed-disc plane invariant of
depth one, the exact momentum support and flavour neutrality of the kernel on the plateau of depth
one, and the flavour neutrality of the plane rows. -/
theorem firstShellSignedSums_of_symbolInvClosed
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p)
    (hFlav : K.ReferenceFlavorNeutral) (hSupp : K.ExactMomentumSupport (jetEnlargedSamplingRadius G 1))
    (hNeut : ∀ l, PlaneFlavourNeutral G ((nativePositionTrackLabels B 1).2.colors 0 l) ∨
      V 0 l = 0)
    (hInv : PlaneLeafSymbolInvClosed G ((nativePositionTrackLabels B 1).2.degree 0)
      ((nativePositionTrackLabels B 1).2.colors 0) ((nativePositionTrackLabels B 1).2.directions 0)
      (V 0) 1 (fun n => (packet7C3SeedPhysicalFactor G n : ℂ)) K) :
    FirstShellSignedSums B G V K :=
  firstShellSignedSums_of_conservedSums B G V K _ hFlav hSupp hNeut
    (firstShellRetainedMomentaBound_jet G) (firstShellConservedSums_of_symbolInvClosed B G V K hInv)

section Physical

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The physical depth-one masked read follows from five facts about the first plane successor
and the selected `bulk` at one: finite variation of the successor rows, the closed-disc plane
invariant of depth one, the exact momentum support and flavour neutrality of `bulk` at one, and the
flavour neutrality of the successor rows. This is conditional on these five hypotheses. -/
theorem ordinaryUVDepthOneRead_of_symbolInvClosed
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hfin : ∀ l, IsFiniteMeasure (selectedOrdinaryUVFirstSuccessor P i g 0 l).variation)
    (hFlav : (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1).ReferenceFlavorNeutral)
    (hSupp : (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart P i) 1))
    (hNeut : ∀ l, PlaneFlavourNeutral (packet7C3SelectedChart P i)
      ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels 1).2.colors 0 l) ∨
      selectedOrdinaryUVFirstSuccessor P i g 0 l = 0)
    (hInv : PlaneLeafSymbolInvClosed (packet7C3SelectedChart P i)
      ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels 1).2.degree 0)
      ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels 1).2.colors 0)
      ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels 1).2.directions 0)
      (selectedOrdinaryUVFirstSuccessor P i g 0) 1
      (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) n : ℂ))
      (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1)) :
    ordinaryUVDepthOneRead P i g :=
  (ordinaryUVDepthOneRead_iff_physicalSignedSums P i g hfin).mpr
    (firstShellSignedSums_of_symbolInvClosed _ _ _ _ hFlav hSupp hNeut hInv)

end Physical

end TiltedIsing.Impl.Reference.Packet7R1

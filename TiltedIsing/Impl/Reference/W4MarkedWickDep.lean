-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4DepBranchSum
public import TiltedIsing.Impl.Reference.PositionShellAssembly
public import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import Mathlib.Tactic

/-! # The one-source sector instance of the vertex-dependent Wick sum

For the one-source (marked) sector the tuple of order `r + 1` has the marked label family `I 1` at
the root vertex and the ordinary family `I 0` at the other vertices
(`nativePositionTupleSector 1`). `markedKernel J V r` is the input kernel `J` at the root and `V`
at the others, which is `fun v => if v = 0 then J else V`. `hasSum_markedWick_labels` is
`hasSum_wick_labels_dep` for this sector structure, with hypotheses stated per sector. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- The input kernels of a one-source order `r + 1`: `J` at the marked root, `V` elsewhere. -/
@[expose] def markedKernel {p : Fin 2 → ℝ × ℝ} (J V : JetKernel p) (r : ℕ) :
    Fin (r + 1) → JetKernel p :=
  Fin.cases J (fun _ => V)

theorem markedKernel_eq_ite {p : Fin 2 → ℝ × ℝ} (J V : JetKernel p) (r : ℕ) (v : Fin (r + 1)) :
    markedKernel J V r v = if v = 0 then J else V := by
  refine Fin.cases ?_ (fun k => ?_) v
  · simp [markedKernel]
  · simp [markedKernel, Fin.succ_ne_zero]

/-- The weighted spatial moments supply the history integrability for vertex-dependent label
families (vertex-dependent version of `planeHintAt_of_spatialMass`; the constant `κ₀` is the same
and is chosen before the chart). -/
theorem planeHintAtDep_of_spatialMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ} {ι : Fin (r + 1) → Type*} (deg : ∀ v, ι v → ℕ)
        (col : ∀ v ℓ, Fin (deg v ℓ) → Bool × Bool)
        (dirs : ∀ v ℓ, Fin (deg v ℓ) → List (Fin 2))
        (U : ∀ v ℓ, VectorMeasure ((Fin (deg v ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ v ℓ, IsFiniteMeasure (U v ℓ).variation],
      (∀ v ℓ, 0 < deg v ℓ) →
      (∀ v ℓ k, (dirs v ℓ k).length ≤ 2) →
      (∀ v ℓ, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
        ∂(U v ℓ).variation) < ⊤) →
      ∀ m (root : Fin (r + 1)) (factor : ℂ),
        PlaneHintAtDep P i j deg col dirs U g m root factor := by
  obtain ⟨κ₀, hκ₀, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j hz κ hκ hcap r ι deg col dirs U hfin hdeg hdirs hmass m root factor
  intro ℓ _ K _
  letI (v : Fin (r + 1)) : IsFiniteMeasure (U v (ℓ v)).variation := hfin v (ℓ v)
  exact hHistory i g j hz κ hκ hcap K root (fun v => dirs v (ℓ v))
    (fun v => hdirs v (ℓ v)) (fun v => ⟨.inl ⟨0, hdeg v (ℓ v)⟩⟩)
    (fun v => U v (ℓ v)) factor (fun v => hmass v (ℓ v))

section Marked

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {I : Fin 2 → Type*} (deg : ∀ m, I m → ℕ)
  (col : ∀ m l, Fin (deg m l) → Bool × Bool) (dirs : ∀ m l, Fin (deg m l) → List (Fin 2))
  (Up : ∀ m l, VectorMeasure ((Fin (deg m l) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- **The one-source Wick sum.**  The sum over the ordered tuples of one-source labels (marked
root, ordinary others) of the weighted contracted plane terms is the weighted sum over the order
of the lattice values with the input kernel `J` at the root and `V` at the other vertices.
PROVEN UNDER FURTHER ASSUMPTIONS: those of `hasSum_wick_labels_dep`, here per sector. -/
theorem hasSum_markedWick_labels [∀ m, Countable (I m)] (hz : ‖z j‖ < 1)
    [hU : ∀ m l, IsFiniteMeasure (Up m l).variation]
    (hdeg2 : ∀ m l, 2 ≤ deg m l) (hdeven : ∀ m l, Even (deg m l))
    (J V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hJ : J.FiniteAt κ ρ s') (hV : V.FiniteAt κ ρ s')
    (hJExact : J.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hVExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hJflav : J.ReferenceFlavorNeutral) (hVflav : V.ReferenceFlavorNeutral)
    (c : ℕ → ℂ)
    (hJInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) (deg 1) (col 1) (dirs 1) (Up 1) j c J)
    (hVInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) (deg 0) (col 0) (dirs 0) (Up 0) j c V)
    (hsize : ∀ m, PlaneLabelSizeData (packet7C3SelectedChart B i) (deg m) (dirs m) (Up m)
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {n : ℕ} (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (hint : ∀ r : ℕ, PlaneHintAtDep B i j (ι := fun v => I (nativePositionTupleSector 1 v))
      (fun v => deg (nativePositionTupleSector 1 v)) (fun v => col (nativePositionTupleSector 1 v))
      (fun v => dirs (nativePositionTupleSector 1 v)) (fun v => Up (nativePositionTupleSector 1 v))
      gc n (0 : Fin (r + 1)) 1)
    (hflav : ∀ (m : Fin 2) (l : I m),
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col m l) ∨ Up m l = 0)
    (hsumP : ∀ r : ℕ, Summable (fun ℓ : NativePositionShellTuple I 1 r =>
      planeWickNormDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
        (fun _ v => deg (nativePositionTupleSector 1 v))
        (fun _ v => col (nativePositionTupleSector 1 v))
        (fun _ v => dirs (nativePositionTupleSector 1 v))
        (fun _ v => Up (nativePositionTupleSector 1 v)) gc c α u (0 : Fin (r + 1)) 1 ℓ))
    (ω : ℕ → ℂ)
    (hsumR : Summable (fun x : (Σ r : ℕ, NativePositionShellTuple I 1 r) =>
      ‖ω x.1‖ * planeWickNormDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
        (fun _ v => deg (nativePositionTupleSector 1 v))
        (fun _ v => col (nativePositionTupleSector 1 v))
        (fun _ v => dirs (nativePositionTupleSector 1 v))
        (fun _ v => Up (nativePositionTupleSector 1 v)) gc c α u (0 : Fin (x.1 + 1)) 1 x.2))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun x : (Σ r : ℕ, NativePositionShellTuple I 1 r) =>
        ω x.1 * planeWickTermDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
          (fun _ v => deg (nativePositionTupleSector 1 v))
          (fun _ v => col (nativePositionTupleSector 1 v))
          (fun _ v => dirs (nativePositionTupleSector 1 v))
          (fun _ v => Up (nativePositionTupleSector 1 v)) gc c α u (0 : Fin (x.1 + 1)) 1 x.2)
      (∑' r : ℕ, ω r * wickFibreValue g (markedKernel J V) α u r) := by
  refine hasSum_wick_labels_dep B i z j (ι := fun _ v => I (nativePositionTupleSector 1 v))
    (fun _ v => deg (nativePositionTupleSector 1 v)) (fun _ v => col (nativePositionTupleSector 1 v))
    (fun _ v => dirs (nativePositionTupleSector 1 v)) (fun _ v => Up (nativePositionTupleSector 1 v))
    hz (fun _ _ l => hdeg2 _ l) (fun _ _ l => hdeven _ l) (markedKernel J V) S hκ0 hρ ?_ ?_ ?_ c
    ?_ (fun _ _ => hsize _) α u huA hcons gc hzj hzn hint (fun _ ℓ v => hflav _ (ℓ v)) hsumP ω
    hsumR g hg
  · intro _ v
    refine Fin.cases ?_ (fun k => ?_) v
    · simpa [markedKernel] using hJ
    · simpa [markedKernel] using hV
  · intro _ v
    refine Fin.cases ?_ (fun k => ?_) v
    · simpa [markedKernel] using hJExact
    · simpa [markedKernel] using hVExact
  · intro _ v
    refine Fin.cases ?_ (fun k => ?_) v
    · simpa [markedKernel] using hJflav
    · simpa [markedKernel] using hVflav
  · intro _ v
    refine Fin.cases ?_ (fun k => ?_) v
    · exact hJInv
    · exact hVInv

/-- **Flattening the grouped one-source Wick sum.**  The weighted grouped series over the ordered
tuples of one-source labels, with absolutely summable norms, is the series over the individual
retained subsets with a positive number of pairs, i.e. over the index type of the untrimmed
one-source Wick rows (`NativePositionMarkedWickIndex`).  Vertex-dependent version of the Wick half
of `hasSum_untrimmedOrdinarySymbol_of_groupedIntegration`. -/
theorem hasSum_markedWick_flatten {value : ℂ} (gc : ℂ) (c : ℕ → ℂ) {n : ℕ}
    (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ) (ω : ℕ → ℂ)
    (hgroup : HasSum (fun x : (Σ r : ℕ, NativePositionShellTuple I 1 r) =>
        ω x.1 * planeWickTermDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
          (fun _ v => deg (nativePositionTupleSector 1 v))
          (fun _ v => col (nativePositionTupleSector 1 v))
          (fun _ v => dirs (nativePositionTupleSector 1 v))
          (fun _ v => Up (nativePositionTupleSector 1 v)) gc c α u (0 : Fin (x.1 + 1)) 1 x.2)
      value)
    (habs : Summable (fun x : (Σ r : ℕ, NativePositionShellTuple I 1 r) =>
      ‖ω x.1‖ * planeWickNormDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
        (fun _ v => deg (nativePositionTupleSector 1 v))
        (fun _ v => col (nativePositionTupleSector 1 v))
        (fun _ v => dirs (nativePositionTupleSector 1 v))
        (fun _ v => Up (nativePositionTupleSector 1 v)) gc c α u (0 : Fin (x.1 + 1)) 1 x.2)) :
    HasSum (fun a : (Σ x : (Σ r : ℕ, NativePositionShellTuple I 1 r),
        {K : NativePositionRetainedSubset
          (fun v => deg (nativePositionTupleSector 1 v) (x.2 v))
          (fun v => col (nativePositionTupleSector 1 v) (x.2 v)) // 0 < K.pairs}) =>
      ω a.1.1 * planeTerm (packet7C3SelectedChart B i) gc j c
        (fun v => col (nativePositionTupleSector 1 v) (a.1.2 v))
        (fun v => Up (nativePositionTupleSector 1 v) (a.1.2 v))
        (fun v => dirs (nativePositionTupleSector 1 v) (a.1.2 v)) α u (0 : Fin (a.1.1 + 1)) 1
        a.2.val) value := by
  classical
  let row := fun a : (Σ x : (Σ r : ℕ, NativePositionShellTuple I 1 r),
        {K : NativePositionRetainedSubset
          (fun v => deg (nativePositionTupleSector 1 v) (x.2 v))
          (fun v => col (nativePositionTupleSector 1 v) (x.2 v)) // 0 < K.pairs}) =>
      ω a.1.1 * planeTerm (packet7C3SelectedChart B i) gc j c
        (fun v => col (nativePositionTupleSector 1 v) (a.1.2 v))
        (fun v => Up (nativePositionTupleSector 1 v) (a.1.2 v))
        (fun v => dirs (nativePositionTupleSector 1 v) (a.1.2 v)) α u (0 : Fin (a.1.1 + 1)) 1
        a.2.val
  have hfib : ∀ x : (Σ r : ℕ, NativePositionShellTuple I 1 r),
      HasSum (fun K : {K : NativePositionRetainedSubset
          (fun v => deg (nativePositionTupleSector 1 v) (x.2 v))
          (fun v => col (nativePositionTupleSector 1 v) (x.2 v)) // 0 < K.pairs} => row ⟨x, K⟩)
        (ω x.1 * planeWickTermDep B i j (ι := fun _ v => I (nativePositionTupleSector 1 v))
          (fun _ v => deg (nativePositionTupleSector 1 v))
          (fun _ v => col (nativePositionTupleSector 1 v))
          (fun _ v => dirs (nativePositionTupleSector 1 v))
          (fun _ v => Up (nativePositionTupleSector 1 v)) gc c α u (0 : Fin (x.1 + 1)) 1 x.2) := by
    intro x
    unfold planeWickTermDep
    rw [Finset.mul_sum]
    exact hasSum_fintype _
  have hnorm : Summable (fun a => ‖row a‖) := by
    apply (summable_sigma_of_nonneg (fun a => norm_nonneg (row a))).2
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [row, tsum_fintype, norm_mul, ← Finset.mul_sum, planeWickNormDep] using habs
  have hWick := hnorm.of_norm.hasSum
  have hGrouped := hWick.sigma hfib
  have hval : (∑' a, row a) = value := hGrouped.unique hgroup
  rw [hval] at hWick
  exact hWick

end Marked

end TiltedIsing.Impl.Reference.Packet7R1

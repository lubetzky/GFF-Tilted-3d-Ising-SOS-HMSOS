-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPhysicalGram
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalWaveMass
import Mathlib.Data.Matrix.Mul
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights

/-! # Jet rescaling of the two principal section waves -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Transfer
open scoped InnerProductSpace

/-- Each principal wave is supported on zero jets, so rescaling the
section slots preserves both ordered wave factors in the covariance. -/
theorem uvPrincipalSectionLift_mul_jetScale
    {n m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ)
    (c : Fin 2) (A : Fin n → V → ℂ) (s : ℂ) :
    let L : Matrix (Fin n) (Fin m) ℂ := vacuumPlanarSpatial_sectionLiftWeights V ix p c A
    let D := Matrix.diagonal (fun i => s ^ (ix i).1.2.order)
    L * D = L ∧ D * L.transpose = L.transpose := by
  classical
  intro L D
  have hzero (i : Fin n) (j : Fin m) (hj : (ix j).1.2.order ≠ 0) : L i j = 0 := by
    unfold L vacuumPlanarSpatial_sectionLiftWeights
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun x _ => ?_
    apply ite_eq_right
    intro h
    apply hj
    rw [h, ix.apply_symm_apply]
    rfl
  have h (i : Fin n) (j : Fin m) : (L * D) i j = L i j := by
    change (L * Matrix.diagonal (fun i => s ^ (ix i).1.2.order)) i j = _
    rw [Matrix.mul_diagonal]
    by_cases hj : (ix j).1.2.order = 0
    · rw [hj, pow_zero, mul_one]
    · rw [hzero i j hj, zero_mul]
  have hm : L * D = L := Matrix.ext h
  refine ⟨hm, ?_⟩
  simpa only [D, Matrix.transpose_mul, Matrix.diagonal_transpose] using congrArg Matrix.transpose hm

/-- The left row and right column masses use the original ordered
waves. Since a row is pinned, this estimate also allows repeated
positions in the outer address map. -/
theorem uvPrincipalSectionLift_rowMass_le_of_spatialMass
    {n m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ)
    (c : Fin 2) (s : Fin n → Pt) (A : Fin n → V → ℂ) (f : Pt → ℂ)
    (hA : ∀ i x, ‖A i x‖ ≤ ‖f (s i - x.val)‖) {a M : ℝ}
    (hf : Summable fun z => firstIntegrationSpatialWeight a z * ‖f z‖)
    (hM : (∑' z, firstIntegrationSpatialWeight a z * ‖f z‖) ≤ M) (i : Fin n) :
    (∑ j, firstIntegrationSpatialWeight a (s i-(ix j).2.val) *
      ‖vacuumPlanarSpatial_sectionLiftWeights V ix p c A i j‖) ≤ Fintype.card JetLeg * M :=
  (uvPrincipalWave_mass_le_of_spatialMass ix p c (fun _ : Fin 1 => s i)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => A i) f (fun _ => hA i) hf hM).1 0

/-- The correction coefficient on the two actual section lifts needs
only the weighted scalar kernel mass for each exterior wave. Both
gauged wave matrices remain in their original covariance orientation. -/
theorem uvPrincipalPhysicalSectionPower_gram_of_spatialMass
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (h : 2*a ≤ κ*Real.sqrt P.s0.val)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (s : Fin d → Pt) (b w : Fin d → V → ℂ) (f g : Pt → ℂ)
    (hb : ∀ i x, ‖b i x‖ ≤ ‖f (s i - x.val)‖)
    (hw : ∀ i x, ‖w i x‖ ≤ ‖g (s i - x.val)‖)
    {M₁ M₂ : ℝ}
    (hf : Summable fun z => firstIntegrationSpatialWeight a z * ‖f z‖)
    (hg : Summable fun z => firstIntegrationSpatialWeight a z * ‖g z‖)
    (hfM : (∑' z, firstIntegrationSpatialWeight a z * ‖f z‖) ≤ M₁)
    (hgM : (∑' z, firstIntegrationSpatialWeight a z * ‖g z‖) ≤ M₂)
    (n : ℕ) :
    let B : Matrix (Fin d) (Fin m) ℂ := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0 b
    let W : Matrix (Fin d) (Fin m) ℂ := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1 w
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let q : ℝ := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    let l := Real.sqrt (Cg * P.s0.val)
    letI := H.normedGroup
    letI := H.innerSpace
    ∃ U V : Fin d → H.gramSpace,
      (∀ i k, (∑ d, ∑ f, B i d * (C * (-(J.transpose * C)) ^ n) d f * W k f) =
        ⟪U i,V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ (Fintype.card JetLeg * M₁)*l) ∧
      (∀ k, ‖V k‖ ≤ (Fintype.card JetLeg * M₂)*(l*q^n)) := by
  intro B W C J q l
  let D := Matrix.diagonal (fun i => (P.s0.val : ℂ) ^ (ix i).1.2.order)
  have hBD : B * D = B := (uvPrincipalSectionLift_mul_jetScale ix O.shell.p 0 b _).1
  have hDW : D * W.transpose = W.transpose := (uvPrincipalSectionLift_mul_jetScale ix O.shell.p 1 w _).2
  have hleft (i : Fin d) :
      (∑ j, firstIntegrationSpatialWeight a (s i-(ix j).2.val) * ‖(B * D) i j‖) ≤
        Fintype.card JetLeg * M₁ := by
    rw [hBD]
    exact uvPrincipalSectionLift_rowMass_le_of_spatialMass ix O.shell.p 0 s b f hb hf hfM i
  have hright (k : Fin d) :
      (∑ j, firstIntegrationSpatialWeight a ((ix j).2.val-s k) * ‖(D * W.transpose) j k‖) ≤
        Fintype.card JetLeg * M₂ := by
    rw [hDW]
    simp_rw [Matrix.transpose_apply, ← neg_sub (s k), firstIntegrationSpatialWeight_neg]
    exact uvPrincipalSectionLift_rowMass_le_of_spatialMass ix O.shell.p 1 s w g hw hg hgM k
  obtain ⟨U, V, hUV, hU, hV⟩ :=
    uvPrincipalPhysicalSectionPower_gram_of_waveMass P O H ha h ix s s B W.transpose n hleft hright
  refine ⟨U, V, ?_, hU, hV⟩
  intro i k
  rw [← hUV]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

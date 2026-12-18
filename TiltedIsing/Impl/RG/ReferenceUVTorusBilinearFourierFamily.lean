-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearRestored
public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearCutoffReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedFourier
import all TiltedIsing.Impl.RG.ReferenceUVTorusBilinearRestored
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import Mathlib.Tactic

/-! # Support and permutations for the restored mixed Fourier family -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The restored mixed family does not depend on the auxiliary pin. -/
theorem referenceUV_torusRestoredBilinearCoefficient_anchor_eq
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n k := by
  let A (c : ReferenceUVBilinearChiralities q) (b : Fin f → Bool × Bool)
      (a : Fin f ⊕ Fin q) :=
    referenceUV_torusRestoredOrderedBilinearCoefficient (r := r) L hL v c b M h n a
  have hA (c : ReferenceUVBilinearChiralities q) (b : Fin f → Bool × Bool)
      (a a' : Fin f ⊕ Fin q) : A c b a = A c b a' :=
    referenceUV_torusRestoredOrderedBilinearCoefficient_anchor_eq L hL v hv c b M h n a a'
  change referenceUV_symmetrizeBilinearCoefficient A χ α j =
    referenceUV_symmetrizeBilinearCoefficient A χ α k
  unfold referenceUV_symmetrizeBilinearCoefficient
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [hA _ _ (p.sumCongr t j) (p.sumCongr t k)]

/-- Ambient extensions of the integrated band leave the restored mixed
coefficient unchanged. The retained probes can therefore use any
sufficiently large finite Fourier space. -/
theorem referenceUV_torusRestoredBilinearCoefficient_eq_of_ambient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M M' : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (hM' : h + (n : ℤ) ≤ M') (j : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M' h n j := by
  rw [referenceUV_torusRestoredBilinearCoefficient_eq_restoreCoefficient L hL v hv,
    referenceUV_torusRestoredBilinearCoefficient_eq_restoreCoefficient L hL v hv,
    referenceUV_torusBilinearCoefficient_eq_of_ambient L hL v χ α M M' h n hM hM']

/-- The sign in the Haar restoration preserves finite variation. -/
theorem referenceUV_torusRestoredBilinearCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n j).variation := by
  rw [referenceUV_torusRestoredBilinearCoefficient_eq_restoreCoefficient L hL v hv]
  let μ := referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j
  have : IsFiniteMeasure μ.variation := bilinearTorus_finiteVariation L hL v χ α M h n j
  exact isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L μ)

/-- The restored mixed coefficient has central representatives at each
slot, including coincident source and fermion sites. -/
theorem referenceUV_torusRestoredBilinearCoefficient_ae_central
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n j).variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
  rw [referenceUV_torusRestoredBilinearCoefficient_eq_restoreCoefficient L hL v hv]
  let μ := referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j
  have : IsFiniteMeasure μ.variation := bilinearTorus_finiteVariation L hL v χ α M h n j
  refine ae_mono (referenceUV_restoreCoefficient_variation_le L μ) ?_
  let P (x : (Fin f ⊕ Fin q) → ℝ × ℝ) :=
    ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i
  change ∀ᵐ x ∂Measure.map (referenceUV_restoreLift L) ((volume : Measure
    (ReferenceUVSquareTorus L)).prod μ.variation), P x
  rw [ae_map_iff (p := P) (referenceUV_restoreLift_measurable L).aemeasurable
    (referenceUV_centralLift_measurableSet L)]
  filter_upwards [] with x i
  unfold referenceUV_restoreLift
  exact congrArg (referenceUV_squareCellLift L) (referenceUV_squareCellLift_quotient L _)

/-- The signed permutation average transports independent source chirality pairs. -/
theorem referenceUV_symmetrizeBilinearCoefficient_map_permute {f q : ℕ}
    (W : (ReferenceUVBilinearChiralities q) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
    referenceUV_symmetrizeBilinearCoefficient W (χ ∘ t) (α ∘ p) ((p.sumCongr t).symm j) =
      (p.sign : ℂ) • (referenceUV_symmetrizeBilinearCoefficient W χ α j).map
        (fun y => y ∘ p.sumCongr t) := by
  classical
  let F := fun (a : Equiv.Perm (Fin f)) (b : Equiv.Perm (Fin q))
    (y : (Fin f ⊕ Fin q) → ℝ × ℝ) => y ∘ a.sumCongr b
  have hF (a : Equiv.Perm (Fin f)) (b : Equiv.Perm (Fin q)) : Measurable (F a b) :=
    Measurable.of_eval fun i => measurable_pi_apply (a.sumCongr b i)
  unfold referenceUV_symmetrizeBilinearCoefficient
  rw [VectorMeasure.map_smul, smul_comm]
  congr 1
  change _ = (p.sign : ℂ) • VectorMeasure.mapGm (F p t) _
  simp only [map_sum, VectorMeasure.mapGm_apply, VectorMeasure.map_smul, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight p).symm
  intro a'
  apply Fintype.sum_equiv (Equiv.mulRight t).symm
  intro b'
  obtain ⟨a, rfl⟩ := (Equiv.mulRight p).surjective a'
  obtain ⟨b, rfl⟩ := (Equiv.mulRight t).surjective b'
  simp only [Equiv.symm_apply_apply]
  change (Equiv.Perm.sign (a * p) : ℂ) •
    (W ((χ ∘ t) ∘ (b * t).symm) ((α ∘ p) ∘ (a * p).symm)
        ((a * p).sumCongr (b * t) ((p.sumCongr t).symm j))).map (F (a * p) (b * t)) =
    (p.sign : ℂ) • (a.sign : ℂ) •
      ((W (χ ∘ b.symm) (α ∘ a.symm) (a.sumCongr b j)).map (F a b)).map (F p t)
  have hχ : (χ ∘ t) ∘ (b * t).symm = χ ∘ b.symm := by
    funext i
    simp [Equiv.Perm.mul_def]
  have hα : (α ∘ p) ∘ (a * p).symm = α ∘ a.symm := by
    funext i
    simp [Equiv.Perm.mul_def]
  have hc : (a * p).sumCongr (b * t) =
      (p.sumCongr t).trans (a.sumCongr b) := by
    ext i
    cases i <;> rfl
  have hj : ((a * p).sumCongr (b * t)) ((p.sumCongr t).symm j) = a.sumCongr b j := by
    rw [hc, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hχ, hα, hj, smul_smul, Equiv.Perm.sign_mul]
  push_cast
  rw [mul_comm (a.sign : ℂ)]
  congr 1
  ext S hS
  rw [VectorMeasure.map_apply _ (hF _ _) hS, VectorMeasure.map_apply _ (hF _ _) hS,
    VectorMeasure.map_apply _ (hF _ _) (hF p t hS)]
  congr 1
  ext x
  change F (a * p) (b * t) x ∈ S ↔ F p t (F a b x) ∈ S
  rw [show F (a * p) (b * t) x = F p t (F a b x) from by funext i; exact congrArg x (Equiv.congr_fun hc i)]

/-- The restored coefficient is alternating in its labeled fermion slots. -/
theorem referenceUV_torusRestoredBilinearCoefficient_map_fermionPerm
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (p : Equiv.Perm (Fin f)) :
    let W := fun (β' : Fin f → Bool × Bool) k =>
      referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ β' M h n k
    (W β j).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin q))) =
      (p.sign : ℂ) • W (β ∘ p) j := by
  intro W
  let A := fun (χ' : ReferenceUVBilinearChiralities q) (β' : Fin f → Bool × Bool) j' =>
    referenceUV_torusRestoredOrderedBilinearCoefficient (r := r) L hL v χ' β' M h n j'
  let t := Equiv.refl (Fin q)
  have he := referenceUV_symmetrizeBilinearCoefficient_map_permute A χ β j p t
  change W (β ∘ p) ((p.sumCongr t).symm j) =
    (p.sign : ℂ) • (W β j).map (fun y => y ∘ p.sumCongr t) at he
  rw [show W (β ∘ p) ((p.sumCongr t).symm j) = W (β ∘ p) j from
    referenceUV_torusRestoredBilinearCoefficient_anchor_eq L hL v hv χ (β ∘ p) M h n _ _] at he
  have hs : (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with hsign | hsign <;> simp [hsign]
  symm
  simpa only [smul_smul, hs, one_smul] using
    congrArg (fun ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ => (p.sign : ℂ) • ν) he

end TiltedIsing.Impl.RG

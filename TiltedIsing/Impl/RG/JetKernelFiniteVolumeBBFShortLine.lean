-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellLineBound
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
public import TiltedIsing.Impl.RG.InfraredTorusBasisDecay
import Mathlib.Tactic

/-! # The short-lift image defect in the weighted line norm

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. A marked tree line must keep a summable spatial
weight after extracting the image reserve. A bound on each entry
alone would discard that summability.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- On the short part of any lift selection, the marked line is
bounded by the same lattice line sum using a reserved spatial
exponent. The estimate is uniform in the quotient size. -/
theorem finiteVolumeBBF_shortImage_weighted_line_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (lift : Q[Γ] → ℤ × ℤ) (hlift : ∀ q, (lift q : Q[Γ]) = q)
    (short : Q[Γ] → Prop) (κ a s R : ℝ) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hshort : ∀ q, short q → ‖rgIntegerDisplacement (lift q)‖ < R)
    (hfar : ∀ q, short q → ∀ γ : Γ, γ ≠ 0 →
      R ≤ ‖rgIntegerDisplacement (lift q + γ.val)‖)
    (hf : Summable (fun x => ‖f x‖ * jetKernelOneStepLineWeight (κ + a) s x)) :
    (∑ q : Q[Γ], (if short q then ‖infraredTorusImageCovariance Γ τ f (lift q) - f (lift q)‖ else 0) *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
      Real.exp (-a * Real.sqrt (s * R)) *
        ∑' x, ‖f x‖ * jetKernelOneStepLineWeight (κ + a) s x := by
  let far : (ℤ × ℤ) → ℂ := fun x => if R ≤ ‖rgIntegerDisplacement x‖ then f x else 0
  let v := Real.exp (-a * Real.sqrt (s * R))
  let F := fun x => τ x * far x
  have hpos (x : ℤ × ℤ) : 1 ≤ jetKernelOneStepLineWeight (κ + a) s x :=
    Real.one_le_exp (mul_nonneg (add_nonneg hκ ha) (Real.sqrt_nonneg _))
  have hf₀ : Summable (fun x => ‖f x‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun x =>
    le_mul_of_one_le_right (norm_nonneg _) (hpos x)
  have hdom (x : ℤ × ℤ) :
      ‖F x‖ * jetKernelOneStepLineWeight κ s x ≤
        v * (‖f x‖ * jetKernelOneStepLineWeight (κ + a) s x) := by
    simp only [F, norm_mul, hτ, one_mul, far]
    split_ifs with hx
    · unfold jetKernelOneStepLineWeight
      rw [mul_left_comm v, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hs)) ha]
    · simp only [norm_zero, zero_mul]
      unfold jetKernelOneStepLineWeight
      positivity
  have hF := (hf.mul_left v).of_nonneg_of_le (fun _ => by
    unfold jetKernelOneStepLineWeight
    positivity) hdom
  have he (q : Q[Γ]) (hq : short q) :
      ‖infraredTorusImageCovariance Γ τ f (lift q) - f (lift q)‖ =
        ‖infraredTwistedPeriodization Γ (fun _ => 1) F q‖ := by
    let x := lift q
    have hsx : Summable (fun γ : Γ => τ γ.val * f (x + γ.val)) := by
      apply Summable.of_norm
      simp only [norm_mul, hτ, one_mul]
      exact hf₀.comp_injective fun i j h => Subtype.ext (add_left_cancel h)
    rw [infraredTorusImageCovariance_sub_eq_firstStepImageRemainder Γ τ f x hsx]
    have hi : firstStepImageRemainder Γ (τ.compAddMonoidHom Γ.subtype) f x =
        infraredTorusImageCovariance Γ τ far x := by
      rw [infraredTorusImageCovariance_eq_image_sum]
      unfold firstStepImageRemainder
      apply tsum_congr
      intro γ
      by_cases hγ : γ = 0
      · subst γ
        simp [far, x, not_le.mpr (hshort q hq)]
      · have hγ' : R ≤ ‖rgIntegerDisplacement (x + γ.val)‖ := hfar q hq γ hγ
        simp only [hγ, ite_false, far, if_pos hγ',
          AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply]
    rw [hi, infraredTorusImageCovariance, norm_mul, norm_inv, hτ, inv_one, one_mul]
    rw [show (x : Q[Γ]) = q from hlift q]
  calc
    _ ≤ ∑ q : Q[Γ], ‖infraredTwistedPeriodization Γ (fun _ => (1 : ℂ)) F q‖ *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q)) := by
      apply Finset.sum_le_sum
      intro q _
      split_ifs with hq
      · rw [he q hq]
      · simp only [zero_mul]
        positivity
    _ ≤ ∑' x, ‖F x‖ * jetKernelOneStepLineWeight κ s x :=
      finiteVolumeJet_periodization_line_le Γ (1 : AddChar (ℤ × ℤ) ℂ)
        (by simp) F κ s hκ hs hF
    _ ≤ _ := (hF.tsum_le_tsum hdom (hf.mul_left v)).trans_eq tsum_mul_left

/-- The actual differentiated shell has the short marked-line
estimate with its original line constant. The quotient weights use
the product norm, so Euclidean period separation is converted once
when choosing the short radius. -/
theorem sourceRGShellBounds_shortImage_weighted_line_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
    (b N : ℝ) (hb : 0 < b) (hN : 0 < N)
    (hshape : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (lift : Q[Γ] → ℤ × ℤ) (hlift : ∀ q, (lift q : Q[Γ]) = q)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ a c₁ cΓ : ℝ)
    (hκ : 0 ≤ κ) (ha : 0 < a) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : SourceRGShellBounds D k (κ + a) c₁ cΓ g)
    (w : Fin 2) (m m' : JetMultiIndex) :
    let s := infraredScale D.shell k
    let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w
    let R := b * N / Real.sqrt 2
    (∑ q : Q[Γ], (if ‖rgIntegerDisplacement (lift q)‖ ≤ R / 4 then
        ‖infraredTorusImageCovariance Γ τ f (lift q) - f (lift q)‖ else 0) *
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
      Real.exp (-a * Real.sqrt (s * (3 * R / 4))) *
        (c₁ * s ^ (m.order + m'.order) / s) := by
  intro s f R
  obtain ⟨S⟩ := hg.1.2
  have hR : 0 < R := by dsimp [R]; positivity
  have hfar (q : Q[Γ]) (hq : ‖rgIntegerDisplacement (lift q)‖ ≤ R / 4)
      (γ : Γ) (hγ : γ ≠ 0) :
      3 * R / 4 ≤ ‖rgIntegerDisplacement (lift q + γ.val)‖ := by
    have hp := P.separation b N hb.le hN.le hshape γ (fun h => hγ (Subtype.ext h))
    have hγnorm : R ≤ ‖rgIntegerDisplacement γ.val‖ := by
      apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
      have h := momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement γ.val)
      exact (hp.trans h).trans_eq (mul_comm _ _)
    have hadd : rgIntegerDisplacement (lift q + γ.val) =
        rgIntegerDisplacement (lift q) + rgIntegerDisplacement γ.val := by
      ext <;> simp [rgIntegerDisplacement, Int.cast_add]
    have h := norm_sub_le (rgIntegerDisplacement (lift q + γ.val))
      (rgIntegerDisplacement (lift q))
    rw [hadd, add_sub_cancel_left, ← hadd] at h
    linarith
  have he (x : ℤ × ℤ) :
      (sourceRGShellPairing D g).value ((jetBlackLabel w, m), x) ((jetWhiteLabel w, m'), 0) =
        f x := by
    fin_cases w <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, f]
  have hs := S.line_summable (jetBlackLabel w, m) (jetWhiteLabel w, m')
  have hbnd := S.line_bound (jetBlackLabel w, m) (jetWhiteLabel w, m')
  simp_rw [he] at hs hbnd
  refine (finiteVolumeBBF_shortImage_weighted_line_le Γ τ hτ f lift hlift
    (fun q => ‖rgIntegerDisplacement (lift q)‖ ≤ R / 4) κ a s (3 * R / 4)
      hκ ha.le S.scale_pos.le (fun _ h => by linarith) hfar hs).trans ?_
  exact mul_le_mul_of_nonneg_left hbnd (Real.exp_pos _).le

end TiltedIsing.Impl.RG

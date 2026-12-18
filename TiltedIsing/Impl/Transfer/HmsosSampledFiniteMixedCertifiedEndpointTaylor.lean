-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSourceCertificate
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarFibre
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellRunningReserve
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldTaylor
import Mathlib.Tactic.Positivity

/-! # The marked periodized endpoint and its signed Taylor coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- On any certified member, the actual marked endpoint on a complete
quotient word is analytic on its packed running disc. Its Taylor
coefficients are the signed sums on the same physical lift fibre.
The fixed field word permits canceling the nonzero engineering
factor when restricting the joint running series to that fibre
(the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.markedEndpointTaylorAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (v : LiquidHoneycombWeights) (hv : v ∈ W.weights)
    (j : ℕ) (E : Finset CoefficientRgEdge)
    (Γ : AddSubgroup (ℤ × ℤ)) (f : {n : ℕ // 2 ≤ n})
    (α : Fin f.val → JetLeg) (x : Fin f.val → Q[Γ]) :
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V := Q.matched.initialInteraction
    let X := {z : Fin f.val → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
    ∀ (φ : X → ℂ), (∀ z, ‖φ z‖ ≤ 1) →
    let child (z : X) (A : CoefficientRgFiniteSource E) :=
      φ z * ((f.val.factorial : ℂ)⁻¹ *
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField Q.kernel D.shell.p)
          j A f.val α z.val)
    let R := C.reserve.radius E
    (∃ p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      HasFPowerSeriesOnBall (fun A => ∑' z, child z A) p 0 R) ∧
    ∀ (m : ℕ) (e : Fin m → E),
      Summable (fun z => ‖coefficientRgSourceTaylorReadout (child z) e‖) ∧
      coefficientRgSourceTaylorReadout (fun A => ∑' z, child z A) e =
        ∑' z, coefficientRgSourceTaylorReadout (child z) e := by
  intro C Q
  let _ := Q.ord
  intro D g H V X φ hφ child R
  let A := C.reserve
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two _)
  obtain ⟨_, _, _, _, _, ⟨_, hSeries, hGrowth⟩, _⟩ := C.point β hlarge hβ ξ hξ v hv
  have hAnalytic (l : ℕ) (F : Finset CoefficientRgEdge) (z : SourceRGFixedMarkWord) : ∃ p,
      HasFPowerSeriesOnBall (𝕜 := ℂ) (fun a : CoefficientRgFiniteSource F =>
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField Q.kernel D.shell.p) l a z.1.val
          (fun i => (z.2 i).1) (fun i => (z.2 i).2)) p 0 (ENNReal.ofReal (A.radius F)) := by
    obtain ⟨p, hp⟩ := hSeries l F z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)
    exact ⟨p, by simpa only [ENNReal.ofReal_coe_nnreal] using hp⟩
  obtain ⟨p, hp, hJoint, _⟩ := hmsosSampledShell_runningDegreeReserve_of_fixedMarkGrowth D g H V Q.kernel
    A.ρ.property.le A.κ.property.le A.growth.property.le A.growth_le A.B.property.le A.R.property
    (fun F => A.radius F) (fun F => by exact_mod_cast A.radius_pos F) A.packed hAnalytic
    (fun l m hm e => by
      let T := coefficientRgSourceTupleSupport e
      let eT (i : Fin m) : T := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      obtain ⟨hSum, hBound⟩ := hGrowth l hm.ne' T eT
      refine ⟨hSum, ?_⟩
      simpa only [sourceRGFixedMarkWordRow, sourceRGFixedMarkWordWeight,
        sourceRGFixedMarkOutgoingWeight, eT, coefficientRgSourceTupleReadout, Function.comp_apply] using hBound)
    j E
  let word (z : X) : SourceRGFixedMarkWord := ⟨f, fun i => (α i, z.val i)⟩
  have hWord : Function.Injective word := by
    intro z z' hzz'
    apply Subtype.ext
    have hField : (fun i => (α i, z.val i)) = fun i => (α i, z'.val i) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hzz').2
    exact funext fun i => congrArg Prod.snd (congrFun hField i)
  let engineering : ℂ :=
    (A.ρ.val ^ f.val * (Real.sqrt s) ^ f.val / (f.val.factorial : ℝ) : ℝ) *
      (s : ℂ) ^ jetWordOrder α
  have hEng : engineering ≠ 0 := by
    unfold engineering
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
    exact ne_of_gt (div_pos
      (mul_pos (pow_pos A.ρ.property _) (pow_pos (Real.sqrt_pos.2 hs) _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  let scalar (z : X) := φ z * (f.val.factorial : ℂ)⁻¹ * engineering⁻¹
  let p' (z : X) := scalar z • p (word z)
  have hR : 0 < R := A.radius_pos E
  have hp' (z : X) : HasFPowerSeriesOnBall (child z) (p' z) 0 R := by
    have h := (hp (word z)).const_smul (c := scalar z)
    rw [ENNReal.ofReal_coe_nnreal] at h
    refine h.congr fun t _ => ?_
    let val := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField Q.kernel D.shell.p)
      j t f.val α z.val
    change scalar z * (engineering * val) = φ z * ((f.val.factorial : ℂ)⁻¹ * val)
    unfold scalar
    rw [← mul_assoc, mul_assoc (φ z * (f.val.factorial : ℂ)⁻¹), inv_mul_cancel₀ hEng, mul_one, mul_assoc]
  let cap := ‖(f.val.factorial : ℂ)⁻¹‖ * ‖engineering⁻¹‖
  have hScalar (z : X) : ‖scalar z‖ ≤ cap := by
    unfold scalar cap
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hφ z)) (norm_nonneg _)
  have hAll : Summable (fun zm : X × ℕ => ‖p' zm.1 zm.2‖ * (R : ℝ) ^ zm.2) := by
    let embed (zm : X × ℕ) : SourceRGFixedMarkWord × ℕ := (word zm.1, zm.2)
    have hEmbed : Function.Injective embed := fun a b hEq =>
      Prod.ext (hWord (congrArg (Prod.fst : SourceRGFixedMarkWord × ℕ → _) hEq))
        (congrArg (Prod.snd : SourceRGFixedMarkWord × ℕ → ℕ) hEq)
    have hFibre := (hJoint.comp_injective hEmbed).mul_left cap
    refine hFibre.of_nonneg_of_le (fun zm => mul_nonneg (norm_nonneg _) (pow_nonneg R.property _)) ?_
    intro ⟨z, m⟩
    let Wz := jetPositionWeight A.κ.val s z.val
    have hW : 1 ≤ Wz := Real.one_le_exp (mul_nonneg A.κ.property.le (Real.sqrt_nonneg _))
    have hP : ‖p' z m‖ ≤ cap * ‖p (word z) m‖ := by
      change ‖scalar z • p (word z) m‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hScalar z) (norm_nonneg _)
    change ‖p' z m‖ * (R : ℝ) ^ m ≤ cap * (Wz * ‖p (word z) m‖ * (R : ℝ) ^ m)
    calc
      _ ≤ (cap * ‖p (word z) m‖) * (R : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hP (pow_nonneg R.property _)
      _ ≤ Wz * ((cap * ‖p (word z) m‖) * (R : ℝ) ^ m) :=
        le_mul_of_one_le_left (mul_nonneg (mul_nonneg
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (pow_nonneg R.property _)) hW
      _ = _ := by ac_rfl
  refine ⟨⟨_, firstSource_hasFPowerSeriesOnBall_tsum child p' 0 R hR hp' hAll⟩, ?_⟩
  intro m e
  have hNorm : Summable (fun z => ‖p' z m‖) := by
    have hR' : 0 < (R : ℝ) := hR
    exact (summable_mul_right_iff (pow_ne_zero _ hR'.ne')).mp (hAll.prod_symm.prod_factor m)
  have hCoef (z : X) : coefficientRgSourceTaylorReadout (child z) e =
      (m.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), p' z m (fun i => Pi.single (e (σ i)) 1) := by
    exact congrArg ((m.factorial : ℂ)⁻¹ * ·)
      ((hp' z).iteratedFDeriv_eq_sum_of_completeSpace (fun i => Pi.single (e i) 1))
  refine ⟨?_, coefficientRgSourceTaylorReadout_tsum_of_powerSeries hR child p' hp' hAll e⟩
  have hEach (σ : Equiv.Perm (Fin m)) :
      Summable (fun z => ‖p' z m (fun i => Pi.single (e (σ i)) 1)‖) := by
    let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (e (σ i)) 1
    refine (hNorm.mul_right (∏ i, ‖v i‖)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    exact fun z => (p' z m).le_opNorm v
  have hTotal : Summable (fun z => ∑ σ : Equiv.Perm (Fin m),
      ‖p' z m (fun i => Pi.single (e (σ i)) 1)‖) := summable_sum fun σ _ => hEach σ
  refine (hTotal.mul_left ‖(m.factorial : ℂ)⁻¹‖).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro z
  rw [hCoef z, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)

end TiltedIsing.Impl.Transfer

end

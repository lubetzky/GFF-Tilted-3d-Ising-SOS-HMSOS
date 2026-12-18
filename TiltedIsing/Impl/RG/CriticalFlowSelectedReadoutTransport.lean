-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedBulkTransport
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartTransport
import Mathlib.Tactic

/-! # Physical readout of a selected planar bulk row

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Undo the unit contraction and external gauge on the
pinned bulk lifts before taking the weighted row sum.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- At retained degree n+2 the normalized selected chart has exactly
the twisted physical row, the perturbation factorial and the output
field normalization. -/
theorem JetKernelOneStepColorDatum.periodizedSelected_physicalRow
    {p : Fin 2 → ℝ × ℝ} {r n : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (hd : d.external = n + 2)
    (V : Fin (r + 1) → JetKernel p) (D : AdaptedInfraredCutoffData)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < cGram) (ζ : ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
    let a : Fin d.external → JetLeg := α ∘ Fin.cast hd
    let y : Fin d.external → Q[Γ] := (Fin.cons 0 x) ∘ Fin.cast hd
    let pin : Fin d.external := Fin.cast hd.symm 0
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let H := (sourceRGShellPairing D g).value
    let K := jetKernelOneStepMaskedInput d.family d.mask V
    finiteVolumeBBFOutputFactor Γ τ ρ s cGram ζ r d.pairs n α x *
      finiteVolumeBBFPeriodizedSelected Γ (q := d.pairs) (n := d.external)
        d.family pin (d.liftedInput V τ ρ s)
        (finiteVolumeBBFLiftedUnitPairing D τ g s cGram) a y =
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        finiteVolumeRelativePeriodization Γ
          (fun j => (χ (α j.succ)).compAddMonoidHom Γ.subtype)
          (fun u => jetKernelOneStepNormalizedContraction d.family H K a
            ((Fin.cons 0 u) ∘ Fin.cast hd)) x := by
  intro a y pin χ H K
  let F (u : Fin d.external → ℤ × ℤ) :=
    jetKernelOneStepNormalizedContraction d.family H K a u
  let X := {u : Fin d.external → ℤ × ℤ // u pin = 0 ∧ ∀ i, (u i : Q[Γ]) = y i}
  let Y := {u : Fin (n + 2) → ℤ × ℤ // u 0 = 0 ∧ ∀ i, (u i : Q[Γ]) = Fin.cons (α := fun _ => Q[Γ]) 0 x i}
  let e : (Fin (n + 2) → ℤ × ℤ) ≃ (Fin d.external → ℤ × ℤ) :=
    { toFun := fun u => u ∘ Fin.cast hd
      invFun := fun u => u ∘ Fin.cast hd.symm
      left_inv := fun u => by funext i; simp
      right_inv := fun u => by funext i; simp }
  let E : Y ≃ X :=
    e.subtypeEquiv
      (by
        intro u
        change _ ↔ (u ∘ Fin.cast hd) pin = 0 ∧
          ∀ i, ((u ∘ Fin.cast hd) i : Q[Γ]) = y i
        simp only [Function.comp_apply, pin, y, Fin.cast_cast, Fin.cast_refl]
        exact and_congr_right fun _ => (finCongr hd).surjective.forall)
  have hprod (u : Y) : (∏ j, χ (a j) ((E u).val j)) = ∏ j, χ (α j) (u.val j) :=
    Fintype.prod_equiv (finCongr hd) _ _ (fun _ => rfl)
  have htsum : (∑' u : X, (∏ j, χ (a j) (u.val j)) * F u.val) =
      (∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j)) *
        finiteVolumeRelativePeriodization Γ
          (fun j => (χ (α j.succ)).compAddMonoidHom Γ.subtype)
          (fun u => F ((Fin.cons 0 u) ∘ Fin.cast hd)) x := by
    rw [← E.tsum_eq (fun u : X => (∏ j, χ (a j) (u.val j)) * F u.val)]
    simp only [hprod]
    exact finiteVolumeBBF_pinned_lift_tsum_eq_periodization Γ τ α x
      (fun u => F (u ∘ Fin.cast hd))
  rw [d.periodizedSelected_eq_physical_lift_sum V D Γ τ g ρ s cGram hs a y pin]
  change _ * (_ * ∑' u : X, (∏ j, χ (a j) (u.val j)) * F u.val) = _
  rw [htsum]
  have horder : jetWordOrder a = jetWordOrder α :=
    Fintype.sum_equiv (finCongr hd) _ _ (fun _ => rfl)
  have hlength : d.pairs + d.pairs + d.external = 2 * d.pairs + (n + 2) := by omega
  rw [horder, hlength]
  unfold finiteVolumeBBFOutputFactor
  have hphase : (∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by
      unfold finiteVolumeBBFLegGauge
      have h := ((τ (infraredLabelFlavor (α i.succ).1)).val_isUnit
        (infraredTorusImageEquiv Γ (x i, 0))).ne_zero
      split_ifs
      · exact inv_ne_zero h
      · exact h)
  have hscale : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hgram : ((cGram * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hc hs).ne'
  have hweight (k : ℕ) :
      ((ρ ^ k * (Real.sqrt s) ^ k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  let U : ℂ := ((ρ ^ (2 * d.pairs + (n + 2)) *
    (Real.sqrt s) ^ (2 * d.pairs + (n + 2)) : ℝ) : ℂ) *
      (((cGram * s : ℝ) : ℂ)⁻¹) ^ d.pairs * (s : ℂ) ^ jetWordOrder α
  let G := ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j)
  let c : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)
  let P := finiteVolumeRelativePeriodization Γ
    (fun j => (χ (α j.succ)).compAddMonoidHom Γ.subtype)
    (fun u => F ((Fin.cons 0 u) ∘ Fin.cast hd)) x
  have hU : U ≠ 0 := mul_ne_zero
    (mul_ne_zero (hweight _) (pow_ne_zero _ (inv_ne_zero hgram))) (pow_ne_zero _ hscale)
  change (c * G⁻¹ * U⁻¹) * (U * (G * P)) = c * P
  calc
    _ = c * (G⁻¹ * G) * (U⁻¹ * U) * P := by ring
    _ = _ := by rw [inv_mul_cancel₀ hphase, inv_mul_cancel₀ hU, mul_one, mul_one]

/-- A signed selected bulk row in the physical torus gauge is
translation invariant before the retained position is pinned. This
is the translation condition for the quotient alternating projection. -/
theorem JetKernelOneStepColorDatum.liftedSelected_translate
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel p) (D : AdaptedInfraredCutoffData)
    (θ : AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cGram : ℝ) (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (t : ℤ × ℤ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let J := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
    let K := d.liftedInput V τ ρ s
    jetKernelOneStepNormalizedContraction d.family J K α (fun i => x i + t) =
      jetKernelOneStepNormalizedContraction d.family J K α x := by
  intro τ J K
  let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
  have heven (i : Fin (r + 1)) : Even (a.words i).length := (d.length i).symm ▸ d.even i
  have hJ (l m : JetLeg × (ℤ × ℤ)) :
      J (l.1, l.2 + t) (m.1, m.2 + t) = J l m := by
    simp only [J, finiteVolumeBBFLiftedUnitPairing, add_sub_add_right_eq_sub]
  have hK (i) (β : Fin (a.words i).length → JetLeg) (y : Fin (a.words i).length → ℤ × ℤ) :
      K i β (fun j => y j + t) = K i β y * ∏ _j : Fin (a.words i).length, (1 : ℂ) := by
    simp only [Finset.prod_const_one, mul_one]
    exact d.liftedInput_translate V θ ρ s i β y t
  have he := jetKernelOneStepContraction_translate a heven J t (fun _ => 1)
    hJ (fun _ _ _ => one_mul _) K hK α x
  simp only [Finset.prod_const_one, mul_one] at he
  unfold jetKernelOneStepNormalizedContraction
  exact congrArg (jetKernelOneStepDatumNormalization a * ·) he

/-- The full external leg phase commutes with alternating in the
retained positions and labels. -/
theorem jetKernelOneStepAlternating_mul_legPhase
    {L X : Type*} {n : ℕ}
    (χ : L → X → ℂ) (F : (Fin n → L) → (Fin n → X) → ℂ)
    (a : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating (fun b y => (∏ j, χ (b j) (y j)) * F b y) a x =
      (∏ j, χ (a j) (x j)) * jetKernelOneStepAlternating F a x := by
  unfold jetKernelOneStepAlternating
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  apply congrArg (((n.factorial : ℂ)⁻¹) * ·)
  apply Finset.sum_congr rfl
  intro σ _
  have hphase : (∏ j, χ ((a ∘ σ) j) ((x ∘ σ) j)) = ∏ j, χ (a j) (x j) :=
    Equiv.prod_comp σ (fun j => χ (a j) (x j))
  dsimp only
  rw [hphase]
  ring

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPeriodizedSeries
public import TiltedIsing.Impl.RG.CriticalFlowSelectedReadoutTransport
import Mathlib.Tactic

/-! # The periodized physical selected datum after projection -/

public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem alternating_cast {m n : ℕ} (h : m = n)
    (F : (Fin m → JetLeg) → (Fin m → ℤ × ℤ) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepAlternating (fun b y => F (b ∘ Fin.cast h) (y ∘ Fin.cast h)) a x =
      jetKernelOneStepAlternating F (a ∘ Fin.cast h) (x ∘ Fin.cast h) := by
  subst n
  rfl

private theorem value_cast {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {m n : ℕ} (h : m = n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    K.value n a x = K.value m (a ∘ Fin.cast h) (x ∘ Fin.cast h) := by
  subst n
  rfl

/-- The pinned selected image row, with its factorial and field factors
restored, projects to the periodization of the actual canonical
datum. The summability premise concerns the single pinned image row. -/
theorem JetKernelOneStepColorDatum.periodizedSelected_alternating_eq_canonical
    (D : AdaptedInfraredCutoffData) {r n : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (hd : d.external = n + 2) (V : Fin (r + 1) → JetKernel D.shell.p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < cGram) (ζ : ℂ) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let H := sourceRGShellPairing D g
    let K := jetKernelOneStepMaskedInput d.family d.mask V
    let b : ℂ := (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2))
    let F (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → ℤ × ℤ) :=
      jetKernelOneStepNormalizedContraction d.family H.value K (a ∘ Fin.cast hd)
        (z ∘ Fin.cast hd)
    let G (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → ℤ × ℤ) :=
      (∏ j, χ (a j) (z j)) * F a z
    let R (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :=
      finiteVolumeBBFOutputFactor Γ τ ρ s cGram ζ r d.pairs n a x *
        finiteVolumeBBFPeriodizedSelected Γ (q := d.pairs) (n := d.external)
          d.family (Fin.cast hd.symm 0) (d.liftedInput V τ ρ s)
          (finiteVolumeBBFLiftedUnitPairing D τ g s cGram)
          (a ∘ Fin.cast hd) ((Fin.cons 0 x) ∘ Fin.cast hd)
    (∀ a (x : Fin (n + 1) → Q[Γ]),
      Summable (fun z : {z : Fin (n + 1) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} =>
        G a (Fin.cons 0 z.val))) →
    let B := ((JetKernel.oneStepColorContraction H (r + 1) d V).smul
      (((r + 1).factorial : ℂ)⁻¹)).normalize ζ
    ∀ a x, finiteVolumeBBFAlternatingRow Γ τ R a x =
      B.periodizedRelativeRow Γ (n + 1) a
        (fun j => (χ (a j.succ)).compAddMonoidHom Γ.subtype) x := by
  intro τ χ H K b F G R hsum B a x
  let U (a : Fin (n + 2) → JetLeg) : ℂ :=
    ((ρ ^ (d.pairs + d.pairs + d.external) *
      (Real.sqrt s) ^ (d.pairs + d.pairs + d.external) : ℝ) : ℂ) *
        (((cGram * s : ℝ) : ℂ)⁻¹) ^ d.pairs * (s : ℂ) ^ jetWordOrder (a ∘ Fin.cast hd)
  have hu (a : Fin (n + 2) → JetLeg) : U a ≠ 0 := by
    have hc' : (((cGram * s : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hc hs).ne')
    unfold U
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (pow_ne_zero _ hc')) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  let L (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → ℤ × ℤ) :=
    jetKernelOneStepNormalizedContraction d.family (finiteVolumeBBFLiftedUnitPairing D τ g s cGram)
      (d.liftedInput V τ ρ s) (a ∘ Fin.cast hd) (z ∘ Fin.cast hd)
  have hL (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → ℤ × ℤ) :
      L a z = U a * G a z := by
    let a' : Fin d.external → JetLeg := a ∘ Fin.cast hd
    let z' : Fin d.external → ℤ × ℤ := z ∘ Fin.cast hd
    let C := ∏ j, χ (a' j) (z' j)
    have hphase : C = ∏ j, χ (a j) (z j) :=
      Fintype.prod_equiv (finCongr hd) _ _ (fun _ => rfl)
    have hh : L a z = (U a * C) * F a z :=
      d.liftedContraction_eq_physical V D τ g ρ s cGram hs a' z'
    calc
      _ = U a * (C * F a z) := hh.trans (mul_assoc _ _ _)
      _ = U a * G a z := congrArg (fun p : ℂ => U a * (p * F a z)) hphase
  have ht (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → ℤ × ℤ) (t : ℤ × ℤ) :
      G a (fun i => z i + t) = G a z := by
    apply mul_left_cancel₀ (hu a)
    rw [← hL, ← hL]
    exact d.liftedSelected_translate V D θ g ρ s cGram (a ∘ Fin.cast hd) (z ∘ Fin.cast hd) t
  let W (a : Fin (n + 2) → JetLeg) (J : (Fin (n + 2) → ℤ × ℤ) → ℂ)
      (x : Fin (n + 1) → Q[Γ]) :=
    finiteVolumeRelativePeriodization Γ (fun j => (χ (a j.succ)).compAddMonoidHom Γ.subtype)
      (fun z => J (Fin.cons 0 z)) x
  have hr : R = fun a x => b * W a (F a) x := by
    funext a x
    exact d.periodizedSelected_physicalRow hd V D Γ τ g ρ s cGram hρ hs hc ζ a x
  have ha : finiteVolumeBBFAlternatingRow Γ τ R a x =
      b * finiteVolumeBBFAlternatingRow Γ τ (fun a x => W a (F a) x) a x := by
    rw [hr]
    unfold finiteVolumeBBFAlternatingRow
    conv_rhs => rw [mul_left_comm, Finset.mul_sum]
    apply congrArg (((n + 2).factorial : ℂ)⁻¹ * ·)
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ha]
  have hp := finiteVolumeBBFAlternatingRow_eq_twistedPeriodization Γ τ F ht hsum a x
  change finiteVolumeBBFAlternatingRow Γ τ (fun a x => W a (F a) x) a x =
    W a (jetKernelOneStepAlternating F a) x at hp
  rw [hp]
  unfold JetKernel.periodizedRelativeRow
  change b * W a (jetKernelOneStepAlternating F a) x = W a (B.value (n + 2) a) x
  have hb (z : Fin (n + 2) → ℤ × ℤ) :
      B.value (n + 2) a z = b * jetKernelOneStepAlternating F a z := by
    let M := JetKernel.oneStepColorContraction H (r + 1) d V
    change ζ⁻¹ ^ ((n + 2) / 2) * ((((r + 1).factorial : ℂ)⁻¹) *
      M.value (n + 2) a z) = _
    have hv : M.value (n + 2) a z = jetKernelOneStepAlternating F a z := by
      calc
        _ = M.value d.external (a ∘ Fin.cast hd) (z ∘ Fin.cast hd) := value_cast M hd a z
        _ = jetKernelOneStepAlternating
            (jetKernelOneStepNormalizedContraction d.family H.value K)
            (a ∘ Fin.cast hd) (z ∘ Fin.cast hd) :=
          JetKernel.oneStepColorContraction_value H (r + 1) d V _ _
        _ = _ := (alternating_cast hd _ a z).symm
    rw [hv]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  unfold W finiteVolumeRelativePeriodization
  rw [← tsum_mul_left]
  apply tsum_congr
  intro γ
  dsimp only
  rw [hb]
  ring

end TiltedIsing.Impl.RG

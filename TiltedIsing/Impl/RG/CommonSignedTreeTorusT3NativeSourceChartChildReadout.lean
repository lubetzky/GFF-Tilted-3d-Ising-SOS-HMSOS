-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSelectedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartInputReadout
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport

/-! # Complete child words in the mixed chart

The relative bulk and absolute sourced charts supply the coefficients of
the same ordered site-word index. The bulk origin and source phases are
those of the corresponding physical polynomial readouts.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The coefficient of a complete ordered word, including its input factorial. -/
@[expose] noncomputable def SourcedBBFChild.siteWordCoefficient
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) :
    SourcedBBFChild Γ → FiniteVolumeBBFSiteWordIndex Γ d → ℂ
  | .bulk u, p => finiteVolumeBBFSiteWordCoefficient Γ τ
      (finiteVolumeJetChartDecode Γ κ ρ s u)
      (fun n => (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ)) p
  | .sourced _ e v, p =>
      let y := finiteVolumeBBFSiteWordCoordinates Γ _ p.2
      (((p.1.val + 2).factorial : ℂ)⁻¹) *
        sourcedJetChartDecode Γ e 2 κ ρ s v p.1.val (fun j => (y j).1) (fun j => (y j).2)

/-- The selected child is its site-word coefficient with the input
factorial restored, restricted to the selected colour and scaled in
unit BBF coordinates. -/
theorem SourcedBBFChild.input_eq_scaled_siteWordCoefficient
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (c : SourcedBBFChild Γ) (f : Fin (2 * d)) (hf : Even (f.val + 2))
    (b : Fin (f.val + 2) → Bool) (α : Fin (f.val + 2) → JetLeg)
    (x : Fin (f.val + 2) → Q[Γ]) :
    c.input τ κ s f.val b α x =
      ((ρ ^ (f.val + 2) * (Real.sqrt s) ^ (f.val + 2) : ℝ) : ℂ) *
        (s : ℂ) ^ jetWordOrder α *
          (if jetKernelOneStepWordColorMask b α then
            ((f.val + 2).factorial : ℂ) *
              c.siteWordCoefficient τ κ ρ s
                ⟨f, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun j => (α j, x j))⟩
          else 0) := by
  have hn : ((f.val + 2).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let y : Fin (f.val + 2) → JetLeg × Q[Γ] := fun j => (α j, x j)
  let p : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨f, (finiteVolumeBBFSiteWordCoordinates Γ _).symm y⟩
  have hp : finiteVolumeBBFSiteWordCoordinates Γ _ p.2 = y :=
    (finiteVolumeBBFSiteWordCoordinates Γ _).apply_symm_apply _
  cases c with
  | bulk u =>
    rw [SourcedBBFChild.input, finiteVolumeBBFRescaledInput_eq_scaled_physical
      Γ τ κ ρ s hρ hs u f.val hf]
    congr 1
    have h := finiteVolumeBBFSiteWordCoefficient_eq_physicalInput Γ τ κ ρ s u p
    change _ = _ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s u f.val
      (fun j => decide (((finiteVolumeBBFSiteWordCoordinates Γ _ p.2) j).1.1.val % 2 = 0))
      (fun j => ((finiteVolumeBBFSiteWordCoordinates Γ _ p.2) j).1)
      (fun j => ((finiteVolumeBBFSiteWordCoordinates Γ _ p.2) j).2) at h
    rw [hp] at h
    change finiteVolumeBBFPhysicalInput Γ τ κ ρ s u f.val b α x =
      if _ then _ * (SourcedBBFChild.bulk u).siteWordCoefficient τ κ ρ s p else 0
    rw [SourcedBBFChild.siteWordCoefficient, h, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    unfold finiteVolumeBBFPhysicalInput
    simp only [y]
    rw [ite_eq_left (show jetKernelOneStepWordColorMask
      (fun j => decide ((α j).1.val % 2 = 0)) α from fun j => by simp)]
  | sourced m e v =>
    rw [SourcedBBFChild.input, sourcedBBFRescaledInput_eq_scaled_physical Γ e κ ρ s hρ hs
      v f.val hf]
    change _ = _ * (if _ then _ * (SourcedBBFChild.sourced m e v).siteWordCoefficient τ κ ρ s p
      else 0)
    rw [SourcedBBFChild.siteWordCoefficient, hp, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- A finite physical selection and its actual mixed-child chart have
the same signed polynomial on the outgoing modes. -/
theorem finiteVolumeBBF_absoluteSelection_eq_mixedChildChartPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d n j m cap : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κIn κ ρ s cg : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (c : Fin (r + 1) → SourcedBBFChild Γ)
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : JetLeg × Q[Γ] → Fin n)
    (ψ : JetLeg × Q[Γ] → GeneratorSpace j)
    (f : Fin (r + 1) → Fin (2 * d)) {e : Fin (r + 1) → ℕ}
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e)
    (color : JetKernelOneStepColorFiber (fun i => (f i).val) e S)
    (pos : Fin m → Q[Γ]) :
    let a := jetKernelOneStepDatumOfFiber (by omega) (fun i => (f i).val) e S color
    a.external - 2 < cap →
    let p := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let g := fun (l z : JetLeg × Q[Γ]) =>
      ((cg * s : ℝ) : ℂ)⁻¹ * ((p l.1)⁻¹ * (p z.1)⁻¹ * C (b l) (w z))
    (∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color.val},
      finiteVolumeBBFAbsoluteSelectionPolynomial Γ
        (fun i => (c i).siteWordCoefficient τ κIn ρ s) C b w ψ f S color.val y.val) =
      sourcedJetChartPolynomial Γ pos κ ρ (s / 2) cap (fun l z => ψ (l, z))
        (sourcedBBFRescaledDatumChart Γ pos κ ρ s cg hρ hs 1 a.nonconstant a.family g
          (fun i => (c i).kernel τ κIn s (a.degree i) (a.color i) (a.length i))) := by
  intro a hcap p g
  have hread := finiteVolumeBBF_absoluteSelection_eq_sourcedChartPolynomial (cap := cap)
    Γ (fun i => (c i).siteWordCoefficient τ κIn ρ s) C b w ψ 1 1 (by simp)
    f S color pos κ ρ s cg hρ hs hcg hcap
  dsimp only at hread
  simp only [one_smul] at hread
  rw [hread]
  congr 2
  funext i α x
  let α' := α ∘ Fin.cast (a.length i).symm
  let x' := x ∘ Fin.cast (a.length i).symm
  have heven : Even ((f i).val + 2) := a.even i
  have hchild := (c i).input_eq_scaled_siteWordCoefficient τ κIn ρ s hρ hs
    (f i) heven (color.val i) α' x'
  unfold SourcedBBFChild.kernel
  change _ = (c i).input τ κIn s (f i).val (color.val i) α' x'
  rw [hchild, Finset.prod_pow_eq_pow_sum]
  have horder : jetWordOrder α' = jetWordOrder α := by
    unfold jetWordOrder
    exact (Fin.castOrderIso (a.length i).symm).toEquiv.sum_comp (fun j => (α j).2.order)
  let scale (l : ℕ) : ℂ := ((ρ ^ l * (Real.sqrt s) ^ l : ℝ) : ℂ)
  let coeff (l : ℕ) := if jetKernelOneStepWordColorMask (color.val i) α' then
    (l.factorial : ℂ) * (c i).siteWordCoefficient τ κIn ρ s
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun j => (α' j, x' j))⟩
    else 0
  change scale (a.family.words i).length * (s : ℂ) ^ jetWordOrder α *
      coeff (a.family.words i).length =
    scale ((f i).val + 2) * (s : ℂ) ^ jetWordOrder α' * coeff ((f i).val + 2)
  exact congrArg₂ (fun l k => scale l * (s : ℂ) ^ k * coeff l) (a.length i) horder.symm

end TiltedIsing.Impl.RG

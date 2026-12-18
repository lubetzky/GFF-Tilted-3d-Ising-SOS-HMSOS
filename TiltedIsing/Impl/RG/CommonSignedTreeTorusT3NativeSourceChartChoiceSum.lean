-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog

/-! # Signed selected-word readout with absolute source positions -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A selected physical contraction reads as the original occurrence
choice sum for arbitrary child rows on a finite carrier. The identity
keeps absolute positions and charges each input-word factorial once. -/
theorem JetKernelOneStepColorDatum.physicalAbsolutePolynomial_eq_choiceSum
    {r m d : ℕ} {L X : Type*} [Fintype L] [Fintype X]
    (a : JetKernelOneStepColorDatum (r + 1)) (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : L × X → Fin m)
    (ψ : L × X → GeneratorSpace d)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → L) →
      (Fin (a.family.words i).length → X) → ℂ) :
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let V i β x := ((a.family.words i).length.factorial : ℂ)⁻¹ * K i β x
    (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ (a.external / 2)) •
      (∑ α : Fin a.external → L, ∑ x : Fin a.external → X,
        jetKernelOneStepContraction a.family (fun l z => C (b l) (w z)) V α x •
          ExteriorAlgebra.ιMulti ℂ a.external (fun j => ψ (α j, x j))) =
    (((r + 1).factorial : ℂ)⁻¹) •
      ∑ y : (i : Fin (r + 1)) → Fin (a.degree i + 2) → L × X,
        let coord := fun k => y (slot.symm k).1 (slot.symm k).2
        (∏ i, V i (fun j => (y i (Fin.cast (a.length i) j)).1)
          (fun j => (y i (Fin.cast (a.length i) j)).2)) •
          finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
            role a.balanced (b ∘ coord) (w ∘ coord) (fun j => t • ψ (coord j)) := by
  intro slot role V
  have h := a.sum_choicePolynomial_eq_contraction C b w (fun z => t • ψ z) V
  dsimp only [Function.comp_def] at h
  dsimp only [slot, role, Function.comp_def]
  rw [h]
  simp only [finiteVolumeBBF_rescale_retained_word a.external_even t ζ ht,
    Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ring

/-- Read one normalized absolute chart selection as the corresponding
finite Grassmann occurrence sum on the physical generators. -/
theorem JetKernelOneStepColorDatum.sourcedDatumChart_eq_choiceSum
    {r m d cap : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (hn : a.external - 2 < cap)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (e : Fin m₀ → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (ψ : JetLeg × Q[Γ] → GeneratorSpace d)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → JetLeg) →
      (Fin (a.family.words i).length → Q[Γ]) → ℂ) :
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let p := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cg * s : ℝ) : ℂ)
    let M := fun i => ((ρ ^ ((a.family.words i).length) *
      (Real.sqrt s) ^ ((a.family.words i).length) : ℝ) : ℂ)
    let out := sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ a.nonconstant a.family
      (fun l z => c⁻¹ * ((p l.1)⁻¹ * (p z.1)⁻¹ * C (b l) (w z)))
      (fun i β y => M i * (∏ j, p (β j)) * K i β y)
    sourcedJetChartPolynomial Γ e κ ρ (s / 2) cap (fun l z => ψ (l, z)) out =
      (((r + 1).factorial : ℂ)⁻¹) •
        ∑ y : (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × Q[Γ],
          let coord := fun k => y (slot.symm k).1 (slot.symm k).2
          (∏ i, ((a.family.words i).length.factorial : ℂ)⁻¹ *
            K i (fun j => (y i (Fin.cast (a.length i) j)).1)
              (fun j => (y i (Fin.cast (a.length i) j)).2)) •
            finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
              role a.balanced (b ∘ coord) (w ∘ coord) (fun j => t • ψ (coord j)) := by
  intro slot role p c M out
  refine Eq.trans ?_ (a.physicalAbsolutePolynomial_eq_choiceSum ζ t ht C b w ψ K)
  have hgeneral {q f : ℕ} (hf : 2 ≤ f) (hcap : f - 2 < cap)
      (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + f))
      (heven : ∀ i, Even (A.words i).length)
      (V : (i : Fin (r + 1)) → (Fin (A.words i).length → JetLeg) →
        (Fin (A.words i).length → Q[Γ]) → ℂ) :
      let M₀ := fun i => ((ρ ^ ((A.words i).length) *
        (Real.sqrt s) ^ ((A.words i).length) : ℝ) : ℂ)
      sourcedJetChartPolynomial Γ e κ ρ (s / 2) cap (fun l z => ψ (l, z))
        (sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ hf A
          (fun l z => c⁻¹ * ((p l.1)⁻¹ * (p z.1)⁻¹ * C (b l) (w z)))
          (fun i β y => M₀ i * (∏ j, p (β j)) * V i β y)) =
        (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ (f / 2)) •
          (∑ α : Fin f → JetLeg, ∑ x : Fin f → Q[Γ],
            jetKernelOneStepContraction A (fun l z => C (b l) (w z))
              (fun i β y => ((A.words i).length.factorial : ℂ)⁻¹ * V i β y) α x •
              ExteriorAlgebra.ιMulti ℂ f (fun j => ψ (α j, x j))) := by
    obtain ⟨n, rfl⟩ : ∃ n, f = n + 2 := ⟨f - 2, by omega⟩
    exact sourcedBBFRescaledDatumChart_polynomial Γ e κ ρ s cg hρ hs hcg ζ (by omega)
      A heven (fun l z => C (b l) (w z)) V (fun l z => ψ (l, z))
  exact hgeneral a.nonconstant hn a.family (fun i => (a.length i).symm ▸ a.even i) K

end TiltedIsing.Impl.RG

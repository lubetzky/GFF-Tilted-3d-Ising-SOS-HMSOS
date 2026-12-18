-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPinnedSum
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBalancedOrder
import Mathlib.Tactic

/-! # Recombination of the pinned planar shell histories -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The common lifted planar coefficient is the cumulant on the plane.
Each signed history is absolutely summable on the pinned carrier, so
it can be recombined before the sum over positions (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_planarVacuumHistorySum_eq_cumulant_of_external_eq_zero
    {p : Fin 2 → ℝ × ℝ} (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ v, ‖θ v‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ ρ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < infraredScale D.shell k)
    {r q n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, Even (degree i + 2))
    (b : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, (V i).FiniteAt κ ρ (infraredScale D.shell k))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (m : ℕ) (α : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ m α j γ, ‖phase m α j γ‖ = 1,
    let e := fun i => finCongr (hlen i)
    let X := {v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) // (v ((a.words root).get (pivot root))).2 = 0}
    let W (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
        (v : Fin (a.words i).length → ℤ × ℤ) :=
      witnessLastModeLiftedVacuumRow (V i) θ ρ s (degree i) (b i)
        (l ∘ (e i).symm) (v ∘ (e i).symm)
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
    let C (v : X) := jetKernelOneStepCovariance G (fun j => v.val (Fin.castAdd n j))
    let normalization := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    let planar (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (v : X) :=
      normalization * (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
        jetKernelOneStepInputProduct a W v.val *
        (contractionCovarianceProduct (C v) h.2.val *
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex (C v) t h.2.val).det)
    (∑ h, ∑' v, planar h v) =
      normalization * ∑' v : X, (jetKernelOneStepInputProduct a W v.val *
        renormalizedVertexCumulant a (C v)) := by
  subst n
  intro s τ χ phase hphase e X W G C nrm planar
  have hG (l m : JetLeg × (ℤ × ℤ)) :
      G l m = τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
          (l.1, l.2 - m.2) (m.1, 0) := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, sub_zero]
  have hsummable (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      Summable (planar h) := by
    have hp := (witnessLastMode_vacuumPinnedSum_sub_eq_liftSum_of_periodized Γ θ hθ D k κ ρ
      c₁ cΓ cGram g hm hg hcost hκ hρ hs a degree hlen heven b V hV h root pivot hphase).1
    have hGeq : G = fun l m =>
        τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
          jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
            (l.1, l.2 - m.2) (m.1, 0) :=
      funext fun l => funext fun m => hG l m
    simp only [planar, C, hGeq]
    exact hp.of_norm
  rw [← Summable.tsum_finsetSum (fun h _ => hsummable h), ← tsum_mul_left]
  apply tsum_congr
  intro v
  rw [renormalizedVertexCumulant_eq_bbf a (fun i => (hlen i).symm ▸ heven i),
    witnessLastMode_vacuumChannel_sum_histories, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [witnessLastMode_vacuumChannel_eq_signedIntegral]
  dsimp only [planar]
  ring

end TiltedIsing.Impl.Transfer

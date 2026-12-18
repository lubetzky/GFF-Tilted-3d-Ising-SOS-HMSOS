-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLocalJet
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorActiveReadout
import Mathlib.Tactic

/-! # Localization of the bilinear part of the signed marked history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The zero-derivative bilinear section of the signed marked site words, with
relative positions measured from the insertion anchor. -/
@[expose] noncomputable def witnessEndpointSampledBilinearIndex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ} (hd : 0 < d)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (p : Fin 2 → Q[Γ]) :
    FiniteVolumeBBFSiteWordIndex Γ d :=
  ⟨⟨0, by omega⟩, (finiteVolumeBBFSiteWordCoordinates Γ 0).symm
    (fun l => ((α l, JetMultiIndex.zero), anchor + p l))⟩

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The anchor term of the sampled Taylor remainder
is the actual local-jet coefficient of the retained site words. The
ordered flavour tuple remains fixed throughout the positional sum. -/
theorem witnessEndpoint_sampledLocalJet_bilinearIndex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ} (hd : 0 < d)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (z : Q[Γ] → ℤ × ℤ) (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :
    let lift (i : FiniteVolumeBBFSiteWordIndex Γ d) (l : Fin (i.1.val + 2)) :=
      z ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor)
    let I := witnessEndpointSampledBilinearIndex Γ hd α anchor
    witnessEndpointSampledLocalJet Γ τ anchor lift m (I 0) =
      ∑ p, m (I p) * (∏ l, witnessEndpointSampledLiftGauge τ (α l) (z (p l)))⁻¹ := by
  intro lift I
  let coord := finiteVolumeBBFSiteWordCoordinates Γ 0
  have hcoord (p : Fin 2 → Q[Γ]) (l : Fin 2) :
      finiteVolumeBBFSiteWordCoordinates Γ (I p).1 (I p).2 l =
        ((α l, JetMultiIndex.zero), anchor + p l) := by
    exact congrFun (coord.apply_symm_apply (fun j => ((α j, JetMultiIndex.zero), anchor + p j))) l
  have hjet : witnessEndpointSampledIsQuadraticJet (I 0) := by
    constructor
    · rfl
    · change (∑ l : Fin 2, ((finiteVolumeBBFSiteWordCoordinates Γ (I 0).1 (I 0).2 l).1.2).order) = 0
      simp only [hcoord, JetMultiIndex.order, JetMultiIndex.zero, Pi.zero_apply, Finset.sum_const_zero]
  have hat : ∀ l : Fin (I 0).1.val.succ.succ,
      (finiteVolumeBBFSiteWordCoordinates Γ (I 0).1 (I 0).2 l).2 = anchor := by
    intro l
    change Fin 2 at l
    rw [hcoord, Pi.zero_apply, add_zero]
  rw [witnessEndpointSampledLocalJet, ite_eq_left hjet]
  unfold witnessEndpointSampledAnchorCoefficient
  dsimp only
  rw [ite_eq_left hat]
  have hL : (fun l : Fin (I 0).1.val.succ.succ =>
      (finiteVolumeBBFSiteWordCoordinates Γ (I 0).1 (I 0).2 l).1) =
      fun l => (α l, JetMultiIndex.zero) := funext fun l => congrArg Prod.fst (hcoord 0 l)
  rw [hL]
  let move : (Fin 2 → Q[Γ]) ≃ (Fin 2 → Q[Γ]) :=
    Equiv.piCongrRight (fun _ => Equiv.addLeft anchor)
  let term (x : Fin 2 → Q[Γ]) :=
    let row : FiniteVolumeBBFSiteWordIndex Γ d := ⟨(I 0).1, coord.symm
      (fun l => ((α l, JetMultiIndex.zero), x l))⟩
    m row * (witnessEndpointSampledWordPhase τ (fun l => (α l, JetMultiIndex.zero)) (lift row))⁻¹
  change (∑ x, term x) = _
  calc
    _ = ∑ p, term (move p) := (move.sum_comp term).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      change m (I p) *
          (witnessEndpointSampledWordPhase τ (fun l => (α l, JetMultiIndex.zero)) (lift (I p)))⁻¹ = _
      congr 2
      unfold witnessEndpointSampledWordPhase
      apply Finset.prod_congr rfl
      intro l _
      simp only [lift, hcoord, add_sub_cancel_left, witnessEndpointSampledLiftGauge]

/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. The signed retained bilinear minus its actual
local jet can be substituted by the sampled derivative rows on any
active chart covered by the plateau. The polynomial equality
preserves the field table used by the following integration. -/
theorem witnessEndpoint_sampledTaylorBilinearRows_activeLocalJet
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ} (hd : 0 < d)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ])
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace n)
    (z : Q[Γ] → ℤ × ℤ) (hz : ∀ x, (z x : Q[Γ]) = x)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let q (a : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
      finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ)
    (∀ a χ, ψ a χ ≠ 0 → (⟨(q a χ).1, (q a χ).2⟩ : ℂ) ∈ jetAdaptedLowRegion D k) →
    let lift (i : FiniteVolumeBBFSiteWordIndex Γ d) (l : Fin (i.1.val + 2)) :=
      z ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor)
    let I := witnessEndpointSampledBilinearIndex Γ hd α anchor
    let word (ν : Fin 2 → JetMultiIndex) (p : Fin 2 → Q[Γ]) :=
      ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
        finiteVolumeBBFSiteField Γ τ ψ (α i) (ν i) (anchor + p i))
    let ν₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
    (∑ p, m (I p) • word ν₀ p) - witnessEndpointSampledLocalJet Γ τ anchor lift m (I 0) • word ν₀ 0 =
      ∑ i : Fin 2, ∑ a : Fin 2, ∑ p,
        witnessEndpointSampledTaylorBilinearRows D.shell k Γ τ α (fun x l => z (x l)) (m ∘ I) i a p •
          word (Function.update ν₀ i (JetMultiIndex.unit a)) p := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  intro q hψ lift I word ν₀
  rw [witnessEndpoint_sampledLocalJet_bilinearIndex Γ hd α anchor τ z m]
  exact witnessEndpoint_sampledTaylorBilinearRows_activeReadout D k Γ τ hτ α anchor ψ
    (fun p i => z (p i)) (fun p i => hz (p i)) (m ∘ I) hψ

end TiltedIsing.Impl.Transfer

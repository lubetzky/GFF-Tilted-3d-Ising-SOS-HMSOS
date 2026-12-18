-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedSelectedFactor
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedMeasuredInputs
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import Mathlib.Tactic

/-! # Actual sampled Wick channels in unit Gram coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A selected signed channel of the measured covariance has one
Gram scale per pair and one derivative weight per contracted slot.
The formula also applies to the vacuum, where no occurrence is
retained. The original channel sign is unchanged (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridChannel_eq_scaledUnit
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {r k f : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (k + k + f))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L R : Fin k → JetLeg × Q[Γ])
    (hL : ∀ i, (L i).1.1.val % 2 = 0)
    (hR : ∀ i, (R i).1.1.val % 2 = 1) :
    let C : Matrix (Fin k) (Fin k) ℂ := fun i j =>
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (L i)) (finiteVolumeBBFSiteLeg Γ (R j))
    let J : Matrix (Fin k) (Fin k) ℂ := fun i j =>
      finiteVolumeJetBBFUnitPairing Γ τ g s c (L i) (R j)
    let degree := (∑ i, (L i).1.2.order) + ∑ j, (R j).1.2.order
    renormalizedVertexBBFChannel a C h.1.val h.2.val =
      (c : ℂ) ^ k * (s : ℂ) ^ degree * renormalizedVertexBBFChannel a J h.1.val h.2.val := by
  intro C J degree
  let u (i : Fin k) := (c : ℂ) * (s : ℂ) ^ (L i).1.2.order
  let v (j : Fin k) := (s : ℂ) ^ (R j).1.2.order
  have hC : C = (fun i j => u i * v j * J i j) := by
    ext i j
    dsimp only [C]
    rw [finiteVolumeBBFGridPairing_eq_scaled_unit Γ τ g s c hs hc _ _ (hL i) (hR j)]
    simp only [u, v, J, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_assoc]
  have hfac : (∏ i, u i) * ∏ j, v j = (c : ℂ) ^ k * (s : ℂ) ^ degree := by
    simp only [u, v, degree, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, pow_add, mul_assoc]
  have hscale := sourceShellHistoryValue_row_column h.1.val a.blackVertex a.whiteVertex
    h.2.val J u v
  rw [← hC, hfac] at hscale
  have hchannel (M : Matrix (Fin k) (Fin k) ℂ) :
      renormalizedVertexBBFChannel a M h.1.val h.2.val =
        sourceRGWickHistorySign a h *
          sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val M := by
    unfold renormalizedVertexBBFChannel sourceRGWickHistorySign sourceShellHistoryValue
    ac_rfl
  rw [hchannel C, hchannel J, hscale]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Resolve a retained measured Wick factor into the actual compatible
histories and restore their exact engineering factors. The covariance
comes from the measured shifted-grid multiplier. Both endpoint products
in a carried comparison therefore use the same unit channel (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_selectedGridFactor_eq_unitChannelSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d n r : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j : ℕ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (words : Fin (r + 1) → List (JetLeg × Q[Γ]))
    (heven : ∀ i, Even (words i).length)
    (S : Finset (Fin (Fintype.card (FirstTreeInputSlot words))))
    (q : HmsosSampledShellAbsoluteWord Γ d) :
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
      ∑ x, finiteVolumeBBFGridBlack Γ τ (site i) (grid x) * G.eigenvalue j x *
        finiteVolumeBBFGridWhite Γ τ (site l) (grid x)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let siteIndex (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
    let labels := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (black ∘ labels) S
    let f := firstTreeRoleCount role .external
    ∀ h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    let output (i : Fin f) := labels (firstTreeRoleExternalSlot role h i)
    (∃ h' : f = 2 * (q.1.val + 1), output ∘ Fin.cast h'.symm = q.2) →
    let σ := firstTreeBalancedRoleEnum role h
    let k := firstTreeRoleCount role .fastBlack
    let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) σ
    let L (i : Fin k) := labels (σ (Fin.castAdd f (Fin.castAdd k i)))
    let R (i : Fin k) := labels (σ (Fin.castAdd f (Fin.natAdd k i)))
    let J : Matrix (Fin k) (Fin k) ℂ := fun i l =>
      finiteVolumeJetBBFUnitPairing Γ τ g s c (L i) (R l)
    let degree := (∑ i, (L i).1.2.order) + ∑ l, (R l).1.2.order
    hmsosSampledShell_selectedWordFactor Γ words C black siteIndex siteIndex S q =
      (c : ℂ) ^ k * (s : ℂ) ^ degree *
        ∑ H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a J H.1.val H.2.val := by
  classical
  intro C black siteIndex labels role f h output hout σ k a L R J degree
  rw [hmsosSampledShell_selectedWordFactor_eq_cumulant_of_output Γ words C black siteIndex
    siteIndex S q heven h hout]
  change renormalizedVertexCumulant a (C.submatrix (siteIndex ∘ L) (siteIndex ∘ R)) = _
  have hC : C.submatrix (siteIndex ∘ L) (siteIndex ∘ R) =
      (fun i l => finiteVolumeBBFGridPairing Γ τ g
        (finiteVolumeBBFSiteLeg Γ (L i)) (finiteVolumeBBFSiteLeg Γ (R l))) := by
    ext i l
    exact (hmsosSampledShell_measuredCovariance_eq_gridPairing Γ τ hτ grid site G j g hg
      (siteIndex (L i)) (siteIndex (R l))).trans (by
        simp only [siteIndex, Equiv.apply_symm_apply])
  have hL (i : Fin k) : (L i).1.1.val % 2 = 0 := by
    have hr : role (σ (Fin.castAdd f (Fin.castAdd k i))) = .fastBlack := by
      exact firstTreeBalancedRoleEnum_black role h i
    unfold L
    revert hr
    simp only [role, firstTreeChoiceRole, Function.comp_apply]
    split_ifs <;> simp_all [black]
  have hR (i : Fin k) : (R i).1.1.val % 2 = 1 := by
    have hr : role (σ (Fin.castAdd f (Fin.natAdd k i))) = .fastWhite := by
      exact firstTreeBalancedRoleEnum_white role h i
    unfold R
    revert hr
    simp only [role, firstTreeChoiceRole, Function.comp_apply]
    split_ifs <;> simp_all [black]
  have ha (i) : Even (a.words i).length := by
    simp only [a, firstTreeOccurrenceRelabel, List.length_map]
    exact firstTreeInputWordFamily_even words heven i
  rw [hC, renormalizedVertexCumulant_eq_sum_sourceRGWickHistory a ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  calc
    _ = renormalizedVertexBBFChannel a _ H.1.val H.2.val := by
      unfold renormalizedVertexBBFChannel sourceRGWickHistorySign sourceShellHistoryValue
      ac_rfl
    _ = _ := hmsosSampledShell_gridChannel_eq_scaledUnit Γ τ g hs hc a H L R hL hR

end TiltedIsing.Impl.Transfer

end

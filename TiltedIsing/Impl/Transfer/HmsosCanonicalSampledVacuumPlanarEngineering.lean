-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumChannels
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarGauge
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import TiltedIsing.Impl.RG.JetKernelOneStepCovariance
import Mathlib.Tactic

/-! # Engineering normalization of the planar vacuum contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

/-- The planar child on the complete ordered word, in the same engineering
units as the measured contraction. The input factorial is paid at the child
and the twist phase is placed on every input leg (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_planarVacuumChild {n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : ℂ :=
  (((ρ * Real.sqrt s : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
    (∏ j, (s : ℂ) ^ (α j).2.order *
      (if (α j).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j).1))⁻¹
        else τ (infraredLabelFlavor (α j).1)) (x j)) * K α x

private theorem sampledVacuum_planarChannel_unit
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (C J : Matrix (Fin q) (Fin q) ℂ) (u v : Fin q → ℂ)
    (hC : C = fun i j => u i * v j * J i j) :
    renormalizedVertexBBFChannel a C h.1.val h.2.val =
      ((∏ i, u i) * ∏ j, v j) * renormalizedVertexBBFChannel a J h.1.val h.2.val := by
  have hscale := sourceShellHistoryValue_row_column h.1.val a.blackVertex a.whiteVertex h.2.val J u v
  rw [← hC] at hscale
  have hchannel (M : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexBBFChannel a M h.1.val h.2.val =
        sourceRGWickHistorySign a h *
          sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val M := by
    unfold renormalizedVertexBBFChannel sourceRGWickHistorySign sourceShellHistoryValue
    ac_rfl
  rw [hchannel C, hchannel J, hscale]
  exact mul_left_comm _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- At external degree zero all twist phases cancel in the planar signed
channel. All jet weights pass from the covariance to the complete incoming
words, and the normalization leaves one input factorial per child.
The identity holds before any spatial or order sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarVacuumChannel_eq_engineering
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {s ρ c : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hc : 0 < c)
    {r q n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let G := (sourceRGShellPairing D g).value
    let C := jetKernelOneStepCovariance G (z ∘ Fin.castAdd n)
    let J := jetKernelOneStepCovariance (fun l m =>
      τ (infraredLabelFlavor l.1.1) (l.2 - m.2) * jetKernelOneStepUnitPairing s c G l m)
      (z ∘ Fin.castAdd n)
    jetKernelOneStepDatumNormalization a *
        (jetKernelOneStepInputProduct a K z * renormalizedVertexBBFChannel a C h.1.val h.2.val) =
      ((c : ℂ) / (ρ : ℂ) ^ 2) ^ q *
        (jetKernelOneStepInputProduct a (fun i => hmsosSampledShell_planarVacuumChild τ ρ s (K i)) z *
          renormalizedVertexBBFChannel a J h.1.val h.2.val) := by
  subst n
  intro G C J
  let phase (l : JetLeg × (ℤ × ℤ)) :=
    (if l.1.1.val % 2 = 0 then (τ (infraredLabelFlavor l.1.1))⁻¹
      else τ (infraredLabelFlavor l.1.1)) l.2
  let Kg i (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ) :=
    (∏ j, phase (α j, x j)) * K i α x
  let Cg := jetKernelOneStepCovariance (fun l m =>
    τ (infraredLabelFlavor l.1.1) (l.2 - m.2) * G l m) (z ∘ Fin.castAdd 0)
  have hg :
      jetKernelOneStepInputProduct a Kg z * renormalizedVertexBBFChannel a Cg h.1.val h.2.val =
        jetKernelOneStepInputProduct a K z * renormalizedVertexBBFChannel a C h.1.val h.2.val := by
    simpa only [Finset.prod_of_isEmpty, one_mul, Kg, phase, Cg, C, G, Function.comp_def] using
      hmsosSampledShell_planarChannel_gauge_eq D g τ a h z K
  let L (i : Fin q) := z (Fin.castAdd 0 (Fin.castAdd q i))
  let R (j : Fin q) := z (Fin.castAdd 0 (Fin.natAdd q j))
  let jet (j : Fin (q + q + 0)) : ℂ := (s : ℂ) ^ (z j).1.2.order
  let u (i : Fin q) : ℂ := ((c * s : ℝ) : ℂ) * (s : ℂ) ^ (L i).1.2.order
  let v (j : Fin q) : ℂ := (s : ℂ) ^ (R j).1.2.order
  have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hGram : ((c * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hc hs).ne'
  have hCg : Cg = fun i j => u i * v j * J i j := by
    ext i j
    simp only [Cg, J, u, v, L, R, jetKernelOneStepCovariance, Function.comp_apply,
      jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing]
    field_simp [hs₀, hGram]
  have hUnit := sampledVacuum_planarChannel_unit a h Cg J u v hCg
  have hJet :
      (∏ i, u i) * ∏ j, v j = ((c * s : ℝ) : ℂ) ^ q * ∏ j, jet j := by
    rw [Fin.prod_univ_add (f := jet), Fin.prod_univ_add]
    simp only [u, v, L, R, jet, Fin.castAdd_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_of_isEmpty, mul_one,
      mul_assoc]
  let l (i : Fin (r + 1)) := (a.words i).length
  let F : ℂ := ∏ i, ((l i).factorial : ℂ)
  let b : ℂ := ((ρ * Real.sqrt s : ℝ) : ℂ)
  have hCount : (∑ i, l i) = q + q := by
    simpa only [l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.add_zero, Nat.cast_id] using jetKernelOneStep_sum_occurrences a (fun _ => (1 : ℕ))
  have hChild : jetKernelOneStepInputProduct a
      (fun i => hmsosSampledShell_planarVacuumChild τ ρ s (K i)) z =
        (b ^ (q + q) / F) * (∏ j, jet j) * jetKernelOneStepInputProduct a Kg z := by
    have hLocal (i : Fin (r + 1)) :
        hmsosSampledShell_planarVacuumChild τ ρ s (K i)
            (fun j => (z ((a.words i).get j)).1) (fun j => (z ((a.words i).get j)).2) =
          (b ^ l i / ((l i).factorial : ℂ)) * (∏ j, jet ((a.words i).get j)) *
            Kg i (fun j => (z ((a.words i).get j)).1) (fun j => (z ((a.words i).get j)).2) := by
      simp only [hmsosSampledShell_planarVacuumChild, Finset.prod_mul_distrib, b, l, jet, Kg, phase]
      ring
    unfold jetKernelOneStepInputProduct
    simp_rw [hLocal]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hCount,
      jetKernelOneStep_prod_occurrences, F]
  have hb : b ^ 2 = (ρ : ℂ) ^ 2 * (s : ℂ) := by
    have hsq : (↑(Real.sqrt s) : ℂ) ^ 2 = (s : ℂ) := by
      exact_mod_cast Real.sq_sqrt hs.le
    simp only [b, Complex.ofReal_mul, mul_pow, hsq]
  have hρ₀ : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hFactor : (((c : ℂ) / (ρ : ℂ) ^ 2) ^ q) * b ^ (q + q) = ((c * s : ℝ) : ℂ) ^ q := by
    rw [show q + q = 2 * q by omega, pow_mul, ← mul_pow, hb, Complex.ofReal_mul]
    congr 1
    field_simp
  rw [← hg, hUnit, hJet, hChild]
  simp only [jetKernelOneStepDatumNormalization, Nat.factorial_zero, Nat.cast_one]
  rw [show (∏ i, ((a.words i).length.factorial : ℂ)) = F from rfl, ← hFactor]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The native signed planar vacuum term uses exactly the engineering
product of marked and ordinary children on the common lifted word.
Its branching factorial and each canonical history sign are preserved.
This is an identity of individual terms of the bulk scale sum
(§5.5.1 [`sec:bulk-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_runningVacuumTerm_eq_planarEngineering
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) {E : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource E → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource E) (u : SourceRGRunningVacuumIndex)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    let ⟨r, d, M, z⟩ := u
    let s := infraredScale D.shell j
    let K (i : Fin (r + 1)) :=
      if i ∈ M.val then sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
      else (sourceRGSourceFreeInput D shells H V₀ j).value
    let Z := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    let J := jetKernelOneStepCovariance (fun l m => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
      jetKernelOneStepUnitPairing s c (sourceRGPairing D shells j).value l m) z
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))) .fastBlack
    sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A u =
      (((r + 1).factorial : ℂ)⁻¹ * ((c : ℂ) / (ρ : ℂ) ^ 2) ^ q) *
        (jetKernelOneStepInputProduct d.family (fun i =>
          hmsosSampledShell_planarVacuumChild τ ρ s (sourceRGRawMaskedInput d.family d.mask K i)) Z *
          ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            renormalizedVertexBBFChannel d.family J h.1.val h.2.val) := by
  classical
  rcases u with ⟨r, d, M, z⟩
  dsimp only
  let s := infraredScale D.shell j
  let K (i : Fin (r + 1)) :=
    if i ∈ M.val then sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
    else (sourceRGSourceFreeInput D shells H V₀ j).value
  let Z := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
    (fun i => (Fin.cast d.vacuum i).elim0)
  let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i k => jetKernelOneStepColorRepresentative (d.color i k))) .fastBlack
  let g := shells j
  let G := (sourceRGPairing D shells j).value
  let C := jetKernelOneStepCovariance G z
  let J := jetKernelOneStepCovariance (fun l m => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
    jetKernelOneStepUnitPairing s c G l m) z
  let input := sourceRGRawMaskedInput d.family d.mask K
  let engineered := fun i => hmsosSampledShell_planarVacuumChild τ ρ s (input i)
  change sourceRGRunningVacuumTerm D shells H V₀ δ₀ j A ⟨r, d, M, z⟩ =
    (((r + 1).factorial : ℂ)⁻¹ * ((c : ℂ) / (ρ : ℂ) ^ 2) ^ q) *
      (jetKernelOneStepInputProduct d.family engineered Z *
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          renormalizedVertexBBFChannel d.family J h.1.val h.2.val)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hZ : Z ∘ Fin.castAdd _ = z := by
    funext i
    simp only [Function.comp_apply, Z, jetKernelOneStepOccurrences, Fin.append_left]
  have hG : (sourceRGShellPairing D g).value = G := rfl
  have hTerm := sourceRGRunningVacuumTerm_eq_bbfChannels D shells H V₀ δ₀ j A ⟨r, d, M, z⟩
  dsimp only at hTerm
  rw [hTerm]
  have hHist :
      (∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
        ∑ c ∈ compatibleContractionHistories S.toList d.family.blackVertex d.family.whiteVertex,
          renormalizedVertexBBFChannel d.family C S c) =
        ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
          renormalizedVertexBBFChannel d.family C h.1.val h.2.val := by
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl (fun _ _ => (Finset.sum_coe_sort _ _).symm)
  rw [hHist, mul_assoc (((r + 1).factorial : ℂ)⁻¹)]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have hh := hmsosSampledShell_planarVacuumChannel_eq_engineering D g τ hs hρ hc
    d.vacuum d.family h Z input
  simpa only [hZ, hG] using hh

end TiltedIsing.Impl.Transfer

end

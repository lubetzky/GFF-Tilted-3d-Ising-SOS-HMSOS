-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartGridOrder
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLogReindex
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedAlignedChoice
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCarryFactors

/-! # Centered order on the measured physical covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Transfer Weak51

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem mixedOrderPolynomial_congr_covariance
    {X I : Type*} [Fintype I] {m n d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    (word : I → List X) (coef : I → ℂ) (black : X → Bool)
    (b w : X → Fin m) (b' w' : X → Fin n)
    (v : X → GeneratorSpace d) (r : ℕ)
    (hcov : ∀ l z, black l = true → black z = false → C (b l) (w z) = D (b' l) (w' z)) :
    finiteVolumeBBFOrderPolynomial C word coef black b w v r =
      finiteVolumeBBFOrderPolynomial D word coef black b' w' v r := by
  unfold finiteVolumeBBFOrderPolynomial
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  apply congrArg (fun z : Algebra d => ((r + 1).factorial : ℂ)⁻¹ •
    (∏ i, coef (p i)) • z)
  unfold finiteVolumeBBFWordPolynomial
  apply Finset.sum_congr rfl
  intro S _
  as_aux_lemma =>
    let label := firstTreeInputSlotLabel (word ∘ p)
    let role := firstTreeChoiceRole (black ∘ label) S
    change (if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then _
      else 0) = (if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then _
      else 0)
    split_ifs with h
    · let f := firstTreeRoleCount role .external
      let q := firstTreeRoleCount role .fastBlack
      let σ := firstTreeBalancedRoleEnum role h
      let left (i : Fin q) := σ (Fin.castAdd f (Fin.castAdd q i))
      let right (i : Fin q) := σ (Fin.castAdd f (Fin.natAdd q i))
      have hb i : black (label (left i)) = true := by
        have hh := firstTreeBalancedRoleEnum_black role h i
        change role (left i) = .fastBlack at hh
        unfold role firstTreeChoiceRole at hh
        split_ifs at hh
        simp_all [Function.comp_apply]
      have hw i : black (label (right i)) = false := by
        have hh := firstTreeBalancedRoleEnum_white role h i
        change role (right i) = .fastWhite at hh
        unfold role firstTreeChoiceRole at hh
        split_ifs at hh
        simp_all [Function.comp_apply]
      have hsub : C.submatrix (fun i => b (label (left i))) (fun j => w (label (right j))) =
          D.submatrix (fun i => b' (label (left i))) (fun j => w' (label (right j))) := by
        ext i j
        exact hcov _ _ (hb i) (hw j)
      dsimp only [finiteVolumeBBFChoicePolynomial]
      change gaussianMarkedTreeCoefficient _ id id _ (C.submatrix _ _) _ • _ =
        gaussianMarkedTreeCoefficient _ id id _ (D.submatrix _ _) _ • _
      simp only [label, left, right, σ, role, f, q, Function.comp_def] at hsub
      simp only [Function.comp_def, hsub]
    · rfl

/-- The two sampled logarithms have the same centered chart readout.
The covariance is the colour-masked unit pairing used by the line and
Gram estimates, and the scalar part retains its physical units. -/
theorem HmsosCanonicalSampledShells.logOrder_sub_eq_mixedChart_add_scalar_of_activeInput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n m m₀ : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j r : ℕ) (V₁ V₀ : Algebra d)
    (hnest : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (e : Fin m → Q[Γ]) (V : SourcedJetChart Γ) (pos : Fin m₀ → Q[Γ])
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    (∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))) →
    (SourcedBBFChild.sourced m e V).siteWordCoefficient τ κ ρ s =
      Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d) K 0 →
    let wave (l : JetLeg × Q[Γ]) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    let bulk := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    E (V₁ + bilinearForm d (G.kinetic j)) = E
      (bulk + hmsosSampledShell_absoluteWordPolynomial Γ wave K) →
    E (V₀ + bilinearForm d (G.kinetic j)) = E bulk →
    let P := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let value := G.logOrder j V₁ (r + 1) - G.logOrder j V₀ (r + 1)
    let chart := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ (2 * d) τ pos κ ρ s cg hρ hs 1 J
        (fun i => if a i then .sourced m e V else .bulk U)
    value = sourcedJetChartPolynomial Γ pos κ ρ (s / 2) (2 * d) (fun l z => P (wave (l, z)))
      chart + grassmannScalarPart d value • 1 := by
  intro τ hg hK wave E bulk hV₁ hV₀ P J value chart
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let slot (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
  let ψ := P ∘ wave
  let cB := (SourcedBBFChild.bulk U).siteWordCoefficient (d := d) τ κ ρ s
  let cS := (SourcedBBFChild.sourced m e V).siteWordCoefficient (d := d) τ κ ρ s
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
    ∑ a, finiteVolumeBBFGridBlack Γ τ (site i) (grid a) *
      G.eigenvalue j a * finiteVolumeBBFGridWhite Γ τ (site l) (grid a)
  have hV₀' : E (V₀ + bilinearForm d (G.kinetic j)) = E
      (bulk + hmsosSampledShell_absoluteWordPolynomial Γ wave (fun _ => 0)) := by
    rw [hV₀]
    simp [hmsosSampledShell_absoluteWordPolynomial]
  have hlog₁ := logOrder_eq_commonIndex_of_activeInput Γ p θ hθ grid site G j r V₁
    hnest hcov κ ρ s hρ hs U hU K hV₁
  have hlog₀ := logOrder_eq_commonIndex_of_activeInput Γ p θ hθ grid site G j r V₀
    hnest hcov κ ρ s hρ hs U hU (fun _ => 0) hV₀'
  dsimp only at hlog₁ hlog₀
  change G.logOrder j V₁ (r + 1) = _ at hlog₁
  rw [← hK] at hlog₁
  have hzero : Function.extend (finiteVolumeBBFAbsoluteWordEmbedding Γ d)
      (fun _ => (0 : ℂ)) 0 = 0 := by
    funext x
    by_cases hx : ∃ y, finiteVolumeBBFAbsoluteWordEmbedding Γ d y = x
    · obtain ⟨y, rfl⟩ := hx
      exact (finiteVolumeBBFAbsoluteWordEmbedding Γ d).injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ hx
  rw [hzero, add_zero] at hlog₀
  let f := Fintype.equivFin (JetLeg × Q[Γ])
  let gain (l z : JetLeg × Q[Γ]) :=
    ((cg * s * s ^ (l.1.2.order + z.1.2.order) : ℝ) : ℂ)
  let D : Matrix (Fin (Fintype.card (JetLeg × Q[Γ]))) (Fin (Fintype.card (JetLeg × Q[Γ]))) ℂ :=
    Matrix.of fun i l => gain (f.symm i) (f.symm l) * J (f.symm i) (f.symm l)
  have hD l z : D (f l) (f z) = gain l z * J l z := by simp [D]
  have hτ : ∀ i x, ‖τ i x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one p θ hθ
  have hcompare l z (hl : black l = true) (hz : black z = false) :
      C (slot l) (slot z) = D (f l) (f z) := by
    have hb : l.1.1.val % 2 = 0 := of_decide_eq_true hl
    have hw : z.1.1.val % 2 = 1 := by
      have hn : z.1.1.val % 2 ≠ 0 := of_decide_eq_false hz
      omega
    rw [hD, ← finiteVolumeBBFGridPairing_eq_scaled_unit Γ τ g s (cg * s) hs
      (mul_pos hcg hs) l z hb hw]
    simpa only [C, Matrix.of_apply, slot, Equiv.apply_symm_apply] using
      hmsosSampledShell_measuredCovariance_eq_gridPairing Γ τ hτ grid site G j g hg
        (slot l) (slot z)
  have hrepl (c : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :=
    mixedOrderPolynomial_congr_covariance C D finiteVolumeBBFSiteWord c black
      slot slot f f ψ r hcompare
  have hvalue : value =
      finiteVolumeBBFOrderPolynomial D finiteVolumeBBFSiteWord (cB + cS) black f f ψ r -
        finiteVolumeBBFOrderPolynomial D finiteVolumeBBFSiteWord cB black f f ψ r := by
    change G.logOrder j V₁ (r + 1) - G.logOrder j V₀ (r + 1) = _
    rw [hlog₁, hlog₀]
    exact congrArg₂ (· - ·) (hrepl (cB + cS)) (hrepl cB)
  have hB y (hy : ¬ Even (y.1.val + 2)) : cB y = 0 := by
    have hy' : ¬ InfraredBalancedLabels y.2.1 := by
      intro hb
      obtain ⟨m, hm⟩ := infraredBalancedLabels_even _ hb
      exact hy ⟨m, by omega⟩
    have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
      y.1.val (fun k => (y.2.1 k, y.2.2.1 k)) hy' y.2.2.2.1
    simp only [cB, SourcedBBFChild.siteWordCoefficient, finiteVolumeBBFSiteWordCoefficient,
      hz, zero_mul, mul_zero]
  have hS y (hy : ¬ Even (y.1.val + 2)) : cS y = 0 := by
    dsimp only [cS]
    rw [hK]
    exact finiteVolumeBBFAbsoluteWord_extend_odd_eq_zero Γ K y hy
  have hchart := finiteVolumeBBF_mixedOrder_sub_bulk_eq_chart_add_scalar Γ τ κ ρ s cg
    hρ hs hcg U e V hB hS D f f ψ pos (r := r)
  dsimp only at hchart
  have hunit :
      (fun (l z : JetLeg × Q[Γ]) => ((cg * s : ℝ) : ℂ)⁻¹ *
        (((s : ℂ) ^ l.1.2.order)⁻¹ * ((s : ℂ) ^ z.1.2.order)⁻¹ * D (f l) (f z))) = J := by
    funext l z
    rw [hD]
    have hc' : (cg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcg.ne'
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    simp only [gain, Complex.ofReal_mul, Complex.ofReal_pow, pow_add]
    field_simp
  rw [hunit, ← hvalue] at hchart
  exact hchart

end TiltedIsing.Impl.RG.Packet3

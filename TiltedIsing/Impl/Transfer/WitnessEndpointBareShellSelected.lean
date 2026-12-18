-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareShellColour
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareEngineering
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartCount
import Mathlib.Tactic

/-! # Retained coefficients of the signed winding difference -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The periodized coefficient of the selected anchored comparison. A fibre
fixes the entire projected word. Thus the lattice lift preserves the ordering
of all internal and retained legs and the signs of their BBF histories. -/
@[expose] noncomputable def witnessEndpointBareShellPeriodizedCoefficient
    {L U X : Type*} [Fintype L] [Fintype U] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (project : X → Fin (q + q + n) → L × U)
    (planar : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → X → ℂ)
    (α : Fin n → L) (x : Fin n → U) : ℂ :=
  ∑ z : Fin (q + q) → L × U,
    ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
      ((a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
        (monomialBasis n).coord (renormalizedExternalMonomial n)
          (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))) *
        (∑' v : {v : X // project v = jetKernelOneStepOccurrences z α x}, planar h v.val)

/-- Group the actual signed contraction and its lattice comparison by the
retained word. Each complete word contributes once to the weighted retained
mass, including when the retained word is empty (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_selectedMass_le
    {L U X : Type*} [Fintype L] [Fintype U] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (J : L × U → L × U → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → U) → ℂ)
    (project : X → Fin (q + q + n) → L × U)
    (planar : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → X → ℂ)
    (weight : (Fin n → U) → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let torus (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (z : Fin (q + q + n) → L × U) :=
      let C := jetKernelOneStepCovariance J (fun j => z (Fin.castAdd n j))
      jetKernelOneStepInputProduct a K z * (contractionCovarianceProduct C h.2.val * I h C)
    (∑ α : Fin n → L, ∑ x : Fin n → U, weight x *
      ‖jetKernelOneStepContraction a J K α x -
        witnessEndpointBareShellPeriodizedCoefficient a project planar α x‖) ≤
      ∑ h, ∑ z : Fin (q + q + n) → L × U,
        weight (fun j => (z (Fin.natAdd (q + q) j)).2) *
          ‖torus h z - ∑' v : {v : X // project v = z}, planar h v.val‖ := by
  intro I torus
  let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let sign (h : H) := (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
    (monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
  have hsign (h : H) : ‖sign h‖ = 1 := by
    obtain ⟨u, hu⟩ := a.wickSign_is_unit_sign
    have hExt : ‖(monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))‖ = 1 :=
      renormalizedExternalExtractionCost_eq_one n
    simp only [sign, norm_mul, hu, firstTree_unitSign_norm, hExt, mul_one]
  have hc (C : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a C =
        ∑ h : H, sign h * (contractionCovarianceProduct C h.2.val * I h C) := by
    rw [renormalizedVertexCumulant_eq_bbf a heven]
    dsimp only [H]
    rw [Fintype.sum_sigma]
    apply (Finset.sum_coe_sort _ _).symm.trans
    apply Finset.sum_congr rfl
    intro S _
    apply (Finset.sum_coe_sort _ _).symm.trans
    apply Finset.sum_congr rfl
    intro h _
    unfold renormalizedVertexBBFChannel sign I
    ring
  let error (h : H) (z : Fin (q + q + n) → L × U) :=
    torus h z - ∑' v : {v : X // project v = z}, planar h v.val
  have hrow (α : Fin n → L) (x : Fin n → U) :
      jetKernelOneStepContraction a J K α x -
        witnessEndpointBareShellPeriodizedCoefficient a project planar α x =
      ∑ z : Fin (q + q) → L × U, ∑ h : H,
        sign h * error h (jetKernelOneStepOccurrences z α x) := by
    unfold jetKernelOneStepContraction witnessEndpointBareShellPeriodizedCoefficient
    rw [tsum_fintype, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    simp only [error, torus, jetKernelOneStepOccurrences, Fin.append_left]
    rw [mul_sub]
    ring
  calc
    _ ≤ ∑ α : Fin n → L, ∑ x : Fin n → U, weight x *
          ∑ z : Fin (q + q) → L × U, ∑ h : H,
            ‖error h (jetKernelOneStepOccurrences z α x)‖ := by
      refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun x _ => ?_
      rw [hrow]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      simpa only [norm_mul, hsign, one_mul] using
        (norm_sum_le Finset.univ (fun h : H => sign h * error h (jetKernelOneStepOccurrences z α x)))
    _ = _ := by
      change _ = ∑ h : H, ∑ z, weight (fun j => (z (Fin.natAdd (q + q) j)).2) * ‖error h z‖
      symm
      rw [Finset.sum_comm]
      let E := jetWickExternalEquiv (L := L) (X := U) (q := q) (n := n)
      let F (z : Fin (q + q + n) → L × U) :=
        ∑ h : H, weight (fun j => (z (Fin.natAdd (q + q) j)).2) * ‖error h z‖
      change (∑ z, F z) = _
      rw [← E.sum_comp F, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [F, E, jetWickExternalEquiv, Equiv.coe_fn_mk, Finset.mul_sum,
        jetKernelOneStepOccurrences, Fin.append_right]

set_option backward.isDefEq.respectTransparency false in
/-- Restore the physical field factors on the retained winding coefficient.
The scalar (M) restores the marked input's factor in both contractions.
The ordinary input factorials are already in their rows, so this conversion
introduces just the branching factorial (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_selectedHalfScale_le_of_historyMass
    {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) (anchor : Q[Γ]) (M : ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → JetLeg) →
      (Fin (a.family.words i).length → Q[Γ]) → ℂ)
    {X : Type*} (project : X → Fin (a.pairs + a.pairs + a.external) → JetLeg × Q[Γ])
    (planar : JetKernelOneStepWickHistories a.family.blackVertex a.family.whiteVertex → X → ℂ)
    (B : ℝ) :
    let W (t : ℝ) (x : Fin a.external → Q[Γ]) :=
      finiteVolumeJetBBFPositionWeight Γ κ t (Fin.cases anchor x)
    let I (h : JetKernelOneStepWickHistories a.family.blackVertex a.family.whiteVertex)
        (C : Matrix (Fin a.pairs) (Fin a.pairs) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.family.blackVertex a.family.whiteVertex C t h.2.val).det
    let torus (h : JetKernelOneStepWickHistories a.family.blackVertex a.family.whiteVertex)
        (z : Fin (a.pairs + a.pairs + a.external) → JetLeg × Q[Γ]) :=
      let C := jetKernelOneStepCovariance J (fun j => z (Fin.castAdd a.external j))
      jetKernelOneStepInputProduct a.family K z * (contractionCovarianceProduct C h.2.val * I h C)
    let ω := (4 / 5 : ℝ) ^ (a.pairs + a.pairs + a.external)
    (∑ h, ∑ z : Fin (a.pairs + a.pairs + a.external) → JetLeg × Q[Γ],
      (ω * ((s ^ 2)⁻¹ * W s (fun j => (z (Fin.natAdd (a.pairs + a.pairs) j)).2))) *
        ‖torus h z - ∑' v : {v : X // project v = z}, planar h v.val‖) ≤ B →
    let F (α : Fin a.external → JetLeg) :=
      (∏ i, ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)) *
        (((cΓ * s : ℝ) : ℂ)⁻¹) ^ a.pairs * (s : ℂ) ^ jetWordOrder α
    let A (α : Fin a.external → JetLeg) :=
      (ρ ^ a.external * (s / 2) ^ ((a.external : ℝ) / 2 - 2) *
        ‖ζ⁻¹ ^ (a.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖) *
        (s / 2) ^ jetWordOrder α
    let C (α : Fin a.external → JetLeg) (x : Fin a.external → Q[Γ]) :=
      jetKernelOneStepContraction a.family J K α x -
        witnessEndpointBareShellPeriodizedCoefficient a.family project planar α x
    let αcost := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
    let δcost := (5 / 4 : ℝ) * (Real.sqrt cΓ / ρ)
    (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
      A α * W (s / 2) x * ‖(F α)⁻¹ * (M * C α x)‖) ≤
      (4 / ((r + 1).factorial : ℝ) *
        ∏ i, αcost ^ a.retained i * δcost ^ (a.degree i + 2 - a.retained i)) * (‖M‖ * B) := by
  intro W I torus ω hB F A C αcost δcost
  let weight (x : Fin a.external → Q[Γ]) := ω * ((s ^ 2)⁻¹ * W s x)
  have hw (x : Fin a.external → Q[Γ]) : 0 ≤ weight x := by
    dsimp [weight, W, ω, finiteVolumeJetBBFPositionWeight]
    positivity
  have hmass := (witnessEndpoint_bareShell_selectedMass_le a.family
    (fun i => (a.length i).symm ▸ a.even i) J K project planar weight hw).trans hB
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hcoeff : ω *
      (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
        ((s ^ 2)⁻¹ * W s x) * ‖C α x‖) ≤ B := by
    have heq : ω *
        (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
          ((s ^ 2)⁻¹ * W s x) * ‖C α x‖) =
        ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ], weight x * ‖C α x‖ := by
      simp only [Finset.mul_sum, weight, mul_assoc]
    rw [heq]
    exact hmass
  have hmass' : (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
        ((s ^ 2)⁻¹ * W s x) * ‖C α x‖) ≤ B / ω := by
    apply (le_div_iff₀ hω).2
    rw [mul_comm]
    exact hcoeff
  let γ := 4 / ((r + 1).factorial : ℝ) *
    (1 / Real.sqrt (2 * ‖ζ‖)) ^ a.external * (Real.sqrt cΓ / ρ) ^ (2 * a.pairs)
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  calc
    _ ≤ ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
          γ * (((s ^ 2)⁻¹ * W s x) * ‖M * C α x‖) := by
      exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun x _ =>
        witnessEndpoint_bareSelectedHalfScale_le a Γ κ ρ s cΓ hκ hρ hs hcΓ ζ hζ
          anchor α x (M * C α x)
    _ = (γ * ‖M‖) * (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
          ((s ^ 2)⁻¹ * W s x) * ‖C α x‖) := by
      simp only [Finset.mul_sum, norm_mul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ => ?_
      ring
    _ ≤ (γ * ‖M‖) * (B / ω) := mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ = _ := by
      rw [← a.fieldCosts_eq αcost δcost]
      have hreserve : (5 / 4 : ℝ) ^ a.external * (5 / 4 : ℝ) ^ (2 * a.pairs) = ω⁻¹ := by
        rw [← pow_add, show a.external + 2 * a.pairs = a.pairs + a.pairs + a.external by omega]
        dsimp only [ω]
        rw [← inv_pow, show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num]
      dsimp only [γ, αcost, δcost]
      rw [div_eq_mul_inv B ω, mul_pow, mul_pow, ← hreserve]
      ring

private theorem insertionColourPart_reindex {T : RGTorusShape} {sites m n : ℕ}
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra sites)
    (h : m = n) (color : Fin n → Bool) :
    witnessInsertionColourPart out Y (color ∘ finCongr h) =
      witnessInsertionColourPart out Y color := by
  subst n
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual first-integrated insertion has a signed coefficient
comparison in the selected physical half-scale norm. The marked input's
original colour budget is multiplied by its own field factor and the
ordinary vertices keep their bulk colour budgets (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_signedSelected_le_of_colourNorm
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (T : RGTorusShape),
        let Γ := torusFirstStepModePeriodLattice T
        ∀ (P : InfraredTorusPeriodBasis Γ) (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
        let τ := finiteVolumeBBFFlavorTwist p θ
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          ∀ (hg : SourceRGShellBounds D k κ c₁ cΓ g), cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
          (ρ : ℝ) (_hρ : 0 < ρ)
          (bulk : Fin (r + 1) → JetKernel p) (_hbulk : ∀ i, i ≠ root → (bulk i).FiniteAt (κ + c) ρ s),
        ∀ {sites d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
          (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
          (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
          (Y : Algebra sites) (hY : SpatialKernelColourBalanced out Y),
          ∀ (xQ : QuotientHexVertex (rgPeriodLattice T.basis)) (x₀ : HexCoord),
          (hx₀ : (x₀ : HexCoord ⧸ rgPeriodLattice T.basis) = xQ.1) →
          ∀ (lift : Fin (2 * sites) → HexCoord),
          (hlift : ∀ j, (lift j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1) →
          ∀ (α₀ c₀ cMark : ℝ) (hcMark : 0 < cMark) (hcm : 2 * cMark ≤ c₀)
          (ha : (2 * κ + cap) * Real.sqrt s ≤ α₀),
          ∀ (hsize : a.degree root + 2 ≤ 2 * sites),
        ∀ (hfinite : ∀ i, (bulk i).FiniteAt κ ρ s),
        let q := a.pairs
        let n := a.external
        let m := (a.family.words root).length
        let origin := -torusFirstStepModeCoordinates x₀
        let markScale := ρ ^ (a.degree root + 2) * (Real.sqrt s) ^ (a.degree root + 2)
        let Broot := singleInsertionNorm out α₀ c₀ xQ
          (witnessInsertionColourPart out Y (a.color root)) / (s ^ 2 * cMark ^ (a.degree root + 2))
        let marked := witnessEndpointBareCenteredRow y cut out grid p
            (witnessInsertionColourPart out Y (a.color root ∘ finCongr (a.length root)))
            (witnessInsertionColourPart_balanced out Y hY _) xQ x₀ hx₀ lift hlift α₀ c₀ cMark κ cap s
            hcMark hcm hκ.le hcap.le (by obtain ⟨S⟩ := hg.1.2; exact S.scale_pos) ha
            m (by change 0 < (a.family.words root).length; rw [a.length]; omega)
            ((a.length root).trans_le hsize)
            (by change Even (a.family.words root).length; rw [a.length]; exact a.even root)
        let V (i : Fin (r + 1)) :
            (Fin (a.family.words i).length → JetLeg) → (Fin (a.family.words i).length → ℤ × ℤ) → ℂ :=
          if hi : i = root then hi.symm ▸ marked else
            fun α x => witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (a.degree i) (a.color i)
              (α ∘ (finCongr (a.length i)).symm) (x ∘ (finCongr (a.length i)).symm)
        let M (i : Fin (r + 1)) :=
          (ρ ^ (a.degree i + 2) * s ^ (((a.degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
            ((bulk i).maskedDegreeNorm (κ + c) s (a.degree i)
              (jetKernelOneStepWordColorMask (a.color i))).toReal
        let X := Σ _ : ℤ × ℤ, {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.family.words root).get (pivot root))).2 = 0}
        let word (z : X) := fun j => ((z.2.val j).1, (z.2.val j).2 + z.1)
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let Z := Fin (q + q + n) → JetLeg × Q[Γ]
        let project (z : X) : Z := proj ∘ word z
        let G₀ := fun l m : JetLeg × (ℤ × ℤ) =>
          let v := l.2 - m.2
          τ (infraredLabelFlavor l.1.1) v *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0)
        let C₀ (z : X) := jetKernelOneStepCovariance G₀ (fun j => word z (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.family.blackVertex a.family.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.family.blackVertex a.family.whiteVertex M t h.2.val).det
        let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
          (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
        let phase := fun (d : ℕ) (α : Fin (d + 2) → JetLeg) (j : Fin (d + 1)) =>
          (χ (α j.succ)).compAddMonoidHom Γ.subtype
        ∀ (hs : 0 < s) (hphase : ∀ d α j γ, ‖phase d α j γ‖ = 1),
        let u := fun i => (bulk i).periodizedChart Γ phase hphase κ ρ s hκ.le _hρ hs (hfinite i)
        let planar (h : JetKernelOneStepWickHistories a.family.blackVertex a.family.whiteVertex) (z : X) :=
          jetKernelOneStepInputProduct a.family V (word z) *
            (contractionCovarianceProduct (C₀ z) h.2.val * I h (C₀ z))
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        let anchor := (origin : Q[Γ])
        let physicalProject (v : X) : Z := fun j => ((project v j).1, (project v j).2 + anchor)
        let Kq (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
            (x : Fin (a.family.words i).length → Q[Γ]) :=
          if i = root then
            if (fun l => decide ((α l).1.val % 2 = 0)) =
                a.color i ∘ finCongr (a.length i) then
              ∑ j : WitnessBareSiteWords sites,
                if witnessBareSiteWord out j = List.ofFn (fun l => (α l, x l)) then
                  witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
                    (Real.sqrt cut.cutoff.d.1) out Y j else 0
            else 0
          else ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
        ∀ ζ : ℂ, ζ ≠ 0 → 0 < cGram →
        let F (α : Fin n → JetLeg) :=
          (∏ i, ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)) *
            (((cGram * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α
        let A (α : Fin n → JetLeg) :=
          (ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) *
            ‖ζ⁻¹ ^ (n / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖) * (s / 2) ^ jetWordOrder α
        let Wq (x : Fin n → Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ (s / 2) (Fin.cases anchor x)
        let Cq (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
          jetKernelOneStepContraction a.family J Kq α x -
            witnessEndpointBareShellPeriodizedCoefficient a.family physicalProject planar α x
        let αcost := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
        let δcost := (5 / 4 : ℝ) * (Real.sqrt cGram / ρ)
        (∑ α : Fin n → JetLeg, ∑ x : Fin n → Q[Γ],
          A α * Wq x * ‖(F α)⁻¹ * ((markScale : ℂ) * Cq α x)‖) ≤
          W * ((4 * Λ ^ r / ((r + 1).factorial : ℝ)) *
            (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => a.degree i + 2 - a.retained i)) : ℝ) *
            (∏ i, αcost ^ a.retained i * δcost ^ (a.degree i + 2 - a.retained i)) *
            ((markScale * Broot) * ∏ i ∈ Finset.univ.erase root, M i)) := by
  obtain ⟨K, c, hK, hc, hcle, hcomp⟩ :=
    witnessEndpoint_bareShell_signedComparison_le_of_colourNorm
      D κ b cstar hκ hb hb₁ hcstar cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro T Γ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r a root pivot
    ρ hρ bulk hbulk sites d y cut out grid Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark hcMark hcm ha
    hsize hfinite q n m origin markScale Broot marked
  let color : Fin m → Bool := a.color root ∘ finCongr (a.length root)
  have hsize' : (a.family.words root).length ≤ 2 * sites := (a.length root).trans_le hsize
  have heven (i : Fin (r + 1)) : Even (a.family.words i).length :=
    (a.length i).symm ▸ a.even i
  have hbound := hcomp T P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost
    hstop A B hJ hA hB Λ hΛ hsum hline a.family root pivot a.degree a.length
    (fun i _ => a.even i) a.color ρ hρ bulk hbulk
    y cut out grid Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark hcMark hcm ha
    hsize' (heven root) hfinite
  intro V M X word proj Z project G₀ C₀ I χ phase hs hphase u planar W anchor physicalProject
    Kq ζ hζ hGram F Aout Wq Cq αcost δcost
  let treeCount : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.family.blackVertex a.family.whiteVertex j = v}))
  let total := W * (treeCount * ((Broot * ∏ i ∈ Finset.univ.erase root, M i) * Λ ^ r))
  have hrow (z : Z) (i : Fin (r + 1)) :
      Kq i (fun j => (z ((a.family.words i).get j)).1) (fun j => (z ((a.family.words i).get j)).2) =
        if i = root then
          if (fun l => decide ((z ((a.family.words root).get l)).1.1.val % 2 = 0)) = color then
            ∑ j : WitnessBareSiteWords sites,
              if witnessBareSiteWord out j = List.ofFn (fun l => z ((a.family.words root).get l)) then
                witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
                  (Real.sqrt cut.cutoff.d.1) out Y j else 0
          else 0
        else
          let l (j : Fin (a.degree i + 2)) :=
            z ((a.family.words i).get ((finCongr (a.length i)).symm j))
          ((a.degree i + 2).factorial : ℂ)⁻¹ *
            finiteVolumeBBFRescaledInput Γ τ κ s (u i) (a.degree i) (a.color i)
              (fun j => (l j).1) (fun j => (l j).2) := by
    by_cases hi : i = root
    · subst i
      simp only [Kq, ite_true, color, Prod.mk.eta]
    · simp only [Kq, ite_eq_right hi, JetKernelOneStepColorDatum.quotientInput]
      rfl
  have hb' := hbound hs hphase
  have hrootScale :
      singleInsertionNorm out α₀ c₀ xQ (witnessInsertionColourPart out Y color) /
          (s ^ 2 * cMark ^ m) = Broot := by
    dsimp only [Broot, color, m]
    rw [insertionColourPart_reindex out Y (a.length root), a.length root]
  have hselected := witnessEndpoint_bareShell_selectedHalfScale_le_of_historyMass a Γ
    κ ρ s cGram hκ.le hρ hs hGram ζ hζ anchor (markScale : ℂ)
    J Kq physicalProject planar total
  have hskip (i : Fin (r + 1)) (u v w : ℂ) :
      (if i = root then u else if i = root then v else w) = (if i = root then u else w) := by
    split_ifs <;> rfl
  have hphysical :=
    hselected (by
      dsimp only [jetKernelOneStepInputProduct, total]
      simp_rw [hrow]
      dsimp only [color, s, m] at hrootScale
      rw [hrootScale] at hb'
      simp only [hskip] at hb'
      exact hb')
  have hmarkScale : ‖(markScale : ℂ)‖ = markScale := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [markScale]; positivity)]
  have hcount : treeCount =
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => a.degree i + 2 - a.retained i)) : ℝ) :=
    congrArg (fun f => (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ)) (funext a.capacity)
  refine hphysical.trans_eq ?_
  rw [hmarkScale]
  dsimp only [total]
  rw [hcount]
  ring

/-- Sum the selected winding masses at fixed complete input degrees.
The marked colour factors are charged to the actual insertion at its
distinguished site, and the retention count uses the same branching
factor as the ordinary shell (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_selection_le_of_selectedBounds
    {T : RGTorusShape} {sites r : ℕ} {p : Fin 2 → ℝ × ℝ}
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (α₀ c₀ cMark κ ρ s : ℝ) (hc₀ : 0 ≤ c₀) (hcMark : 0 < cMark) (hρ : 0 < ρ) (hs : 0 < s)
    (d : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, i ≠ root → (V i).FiniteAt κ ρ s)
    (w b t Λ : ℝ) (hw : 0 ≤ w) (hb : 0 ≤ b) (ht : 0 ≤ t) (hΛ : 0 ≤ Λ) :
    let F := jetKernelOneStepRetainedBox d
    let R (Z : Algebra sites) :=
      (ρ ^ (d root + 2) * (Real.sqrt s) ^ (d root + 2)) *
        (singleInsertionNorm out α₀ c₀ x Z / (s ^ 2 * cMark ^ (d root + 2)))
    let E (i : Fin (r + 1)) :=
      ρ ^ (d i + 2) * s ^ (((d i + 2 : ℕ) : ℝ) / 2 - 2)
    let M (i : Fin (r + 1)) (col : Fin (d i + 2) → Bool) :=
      E i * ((V i).maskedDegreeNorm κ s (d i) (jetKernelOneStepWordColorMask col)).toReal
    ∀ mass : (e : {e // e ∈ F}) → (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) →
      JetKernelOneStepColorFiber d e.val S → ℝ,
    (∀ e S col, 0 ≤ mass e S col) →
    (∀ e S col, mass e S col ≤ w *
      ((4 * Λ ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e.val i)) : ℝ) *
        (∏ i, b ^ (e.val i) * t ^ (d i + 2 - e.val i)) *
        (R (witnessInsertionColourPart out Y (col.val root)) *
          ∏ i ∈ Finset.univ.erase root, M i (col.val i)))) →
    (∑ e, ∑ S, ∑ col, mass e S col) ≤ w *
      (jetKernelOneStepCountedBranching (fun i => d i + 2) b t Λ *
        (R (witnessInsertionDegreePart Y (d root + 2)) *
          ∏ i ∈ Finset.univ.erase root, E i * ((V i).degreeNorm κ s (d i)).toReal)) := by
  intro F R E M mass hmass hbound
  let D (e : {e // e ∈ F}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :=
    JetKernelOneStepColorFiber d e.val S
  let U (i : Fin (r + 1)) :=
    if i = root then R (witnessInsertionDegreePart Y (d root + 2))
    else E i * ((V i).degreeNorm κ s (d i)).toReal
  let P (i : Fin (r + 1)) (col : Fin (d i + 2) → Bool) :=
    if hi : i = root then R (witnessInsertionColourPart out Y (hi ▸ col))
    else M i col
  have hU (i : Fin (r + 1)) : 0 ≤ U i := by
    dsimp only [U]
    split_ifs
    · unfold R singleInsertionNorm
      positivity
    · exact mul_nonneg (by dsimp only [E]; positivity) ENNReal.toReal_nonneg
  have hprod (col : (i : Fin (r + 1)) → Fin (d i + 2) → Bool) :
      (∏ i, P i (col i)) = R (witnessInsertionColourPart out Y (col root)) *
        ∏ i ∈ Finset.univ.erase root, M i (col i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    simp only [P, dite_true]
    congr 1
    exact Finset.prod_congr rfl fun i hi => dite_eq_right (Finset.ne_of_mem_erase hi)
  have hprodU : (∏ i, U i) = R (witnessInsertionDegreePart Y (d root + 2)) *
      ∏ i ∈ Finset.univ.erase root, E i * ((V i).degreeNorm κ s (d i)).toReal := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    simp only [U, ite_true]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  have hpart (e : {e // e ∈ F}) (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :
      (∑ col : D e S, ∏ i, P i (col.val i)) ≤ ∏ i, U i := by
    let colors := (Finset.univ : Finset (D e S)).image Subtype.val
    let L := ρ ^ (d root + 2) * (Real.sqrt s) ^ (d root + 2)
    let Q (Z : Algebra sites) := singleInsertionNorm out α₀ c₀ x Z / (s ^ 2 * cMark ^ (d root + 2))
    let V₀ := ∏ i ∈ Finset.univ.erase root, E i * ((V i).degreeNorm κ s (d i)).toReal
    have hcolors :
        (∑ col : D e S, Q (witnessInsertionColourPart out Y (col.val root)) *
          ∏ i ∈ Finset.univ.erase root, M i (col.val i)) ≤
        Q (witnessInsertionDegreePart Y (d root + 2)) * V₀ := by
      have h := witnessEndpoint_bareShell_colourBudgets_le out Y x α₀ c₀ cMark κ ρ s
        hc₀ hcMark hρ hs d root V hV colors
      dsimp only [colors] at h
      let loss (col : (i : Fin (r + 1)) → Fin (d i + 2) → Bool) :=
        Q (witnessInsertionColourPart out Y (col root)) *
          ∏ i ∈ Finset.univ.erase root, M i (col i)
      have heq : (∑ col ∈ colors, loss col) = ∑ col : D e S, loss col.val := by
        exact Finset.sum_image (f := loss) (g := fun (col : D e S) => col.val)
          (fun _ _ _ _ hEq => Subtype.ext hEq)
      change (∑ col ∈ colors, loss col) ≤ _ at h
      rw [heq] at h
      exact h
    calc
      _ = L * ∑ col : D e S, Q (witnessInsertionColourPart out Y (col.val root)) *
          ∏ i ∈ Finset.univ.erase root, M i (col.val i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro col _
        rw [hprod]
        change (L * _) * _ = L * (_ * _)
        exact mul_assoc _ _ _
      _ ≤ L * (Q (witnessInsertionDegreePart Y (d root + 2)) * V₀) :=
        mul_le_mul_of_nonneg_left hcolors (by dsimp [L]; positivity)
      _ = _ := by rw [hprodU]; exact (mul_assoc _ _ _).symm
  have hF : F ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)) := Finset.Subset.rfl
  have hcount := finiteVolumeBBF_selection_defect_sum_le_of_datum_bounds F hF
    hU D (fun e S col i => P i (col.val i)) hpart w b t hw hb ht hΛ mass
    (fun e S col => by
      rw [Real.norm_of_nonneg (hmass e S col), hprod, Nat.add_sub_cancel]
      exact hbound e S col)
  simpa only [Real.norm_of_nonneg (hmass _ _ _), hprodU] using hcount

/-- The complete marked degree sum at the bare shell uses the insertion
norm once. The field weight is absorbed by the radius of that norm
(eq. (5.60) [`eq:single-insertion-norm`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_markedDegreeSum_le
    {T : RGTorusShape} {sites : ℕ}
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (α₀ c₀ cMark ρ s : ℝ) (hc₀ : 0 ≤ c₀) (hcMark : 0 < cMark)
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hscale : ρ * Real.sqrt s ≤ cMark) :
    (∑ l : Fin (2 * sites),
      (ρ ^ (l.val + 1) * (Real.sqrt s) ^ (l.val + 1)) *
        (singleInsertionNorm out α₀ c₀ x (witnessInsertionDegreePart Y (l.val + 1)) /
          (s ^ 2 * cMark ^ (l.val + 1)))) ≤ singleInsertionNorm out α₀ c₀ x Y / s ^ 2 := by
  have hcoef (m : ℕ) :
      ρ ^ m * (Real.sqrt s) ^ m ≤ cMark ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hρ (Real.sqrt_nonneg _)) hscale _
  have hnorm (Z : Algebra sites) : 0 ≤ singleInsertionNorm out α₀ c₀ x Z := by
    unfold singleInsertionNorm
    positivity
  calc
    _ ≤ ∑ l : Fin (2 * sites),
        cMark ^ (l.val + 1) *
          (singleInsertionNorm out α₀ c₀ x (witnessInsertionDegreePart Y (l.val + 1)) /
            (s ^ 2 * cMark ^ (l.val + 1))) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hcoef _)
        (div_nonneg (hnorm _) (by positivity))
    _ = (∑ l : Fin (2 * sites),
        singleInsertionNorm out α₀ c₀ x (witnessInsertionDegreePart Y (l.val + 1))) / s ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      have hpow : cMark ^ (l.val + 1) ≠ 0 := pow_ne_zero _ hcMark.ne'
      field_simp [hs.ne', hpow]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg s)
      rw [← witnessInsertionDegreePart_norm_sum out α₀ c₀ x Y]
      exact le_add_of_nonneg_left (norm_nonneg _)

end TiltedIsing.Impl.Transfer

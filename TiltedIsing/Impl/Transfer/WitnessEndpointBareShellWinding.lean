-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointShellDatumDefect
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareCenteredRows
import Mathlib.Tactic

/-! # Summed winding bound for the first-integrated insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The winding majorant for one BBF occurrence family applies to the
actual insertion row. The lift is written relative to the insertion's
source, so its pivot weight is paid by the anchored insertion norm
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_anchoredDefect_sum_le_of_insertionNorm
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
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
          (_heven : ∀ i, i ≠ root → Even (degree i + 2))
          (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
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
          ∀ (hsize : (a.words root).length ≤ 2 * sites) (hroot : Even (a.words root).length),
        let m := (a.words root).length
        let origin := -torusFirstStepModeCoordinates x₀
        let Broot := singleInsertionNorm out α₀ c₀ xQ Y / (s ^ 2 * cMark ^ m)
        let marked := witnessEndpointBareCenteredRow y cut out grid p
            Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark κ cap s
            hcMark hcm hκ.le hcap.le (by obtain ⟨S⟩ := hg.1.2; exact S.scale_pos) ha
            m (by change 0 < (a.words root).length; rw [hlen]; omega) hsize hroot
        (∀ v : Fin m → JetLeg × Q[Γ],
          let fibre := {w : Fin m → JetLeg × (ℤ × ℤ) //
            (fun j => ((w j).1, (((w j).2 + origin : ℤ × ℤ) : Q[Γ]))) = v}
          HasSum (fun w : fibre => marked (fun j => (w.val j).1) (fun j => (w.val j).2))
            (∑ i : WitnessBareSiteWords sites, if witnessBareSiteWord out i = List.ofFn v then
              witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
                (Real.sqrt cut.cutoff.d.1) out Y i else 0) ∧
          Summable (fun w : fibre => ‖marked (fun j => (w.val j).1) (fun j => (w.val j).2)‖)) ∧
        let V (i : Fin (r + 1)) :
            (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → ℤ × ℤ) → ℂ :=
          if hi : i = root then hi.symm ▸ marked else
            fun α x => witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
              (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)
        let M (i : Fin (r + 1)) :=
          (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
            ((bulk i).maskedDegreeNorm (κ + c) s (degree i)
              (jetKernelOneStepWordColorMask (col i))).toReal
        let X := Σ _ : ℤ × ℤ, {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0}
        let word (z : X) := fun j => ((z.2.val j).1, (z.2.val j).2 + z.1)
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : X => jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => word z (Fin.castAdd n j))
        let C₀ := fun z : X => jetKernelOneStepCovariance G (fun j => word z (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let score := fun (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) =>
          (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
            (fun i : Fin (n + 1) => (Fin.cases (0 : ℤ × ℤ)
              (fun j => (word z (Fin.natAdd (q + q) j)).2) i : Q[Γ]))) *
              ‖jetKernelOneStepInputProduct a V (word z) *
                (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, score z h) ∧
          (∑' z, ∑ h, score z h) ≤ W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((Broot * ∏ i ∈ Finset.univ.erase root, M i) * Λ ^ r)) := by
  obtain ⟨K, c, hK, hc, hcle, hdefect⟩ :=
    witnessEndpoint_shellDatum_anchoredDefect_sum_le D κ b cstar hκ hb hb₁ hcstar cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro T Γ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsumLine hline r q n a root pivot degree hlen heven col
    ρ hρ bulk hbulk sites d y cut out grid Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark hcMark hcm ha
    hsize hroot m origin Broot
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  intro marked
  have hmpos : 0 < m := by change 0 < (a.words root).length; rw [hlen]; omega
  obtain ⟨hrow, hmass⟩ := (witnessEndpoint_bareCenteredRow_of_anchoredNorm
    y cut out grid p Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark κ cap s hcMark hcm hκ.le hcap.le
    hs ha m hmpos hsize hroot).choose_spec
  refine ⟨hrow, ?_⟩
  let pin := pivot root
  let mass (v : Fin m → JetLeg × (ℤ × ℤ)) (radius : ℝ) :=
    (s ^ 2)⁻¹ * (jetPositionWeight (κ + radius) s (fun i => (v i).2 - (v pin).2) *
      jetKernelOneStepLineWeight κ s (-(v pin).2)) *
      ‖marked (fun i => (v i).1) (fun i => (v i).2)‖
  obtain ⟨hsum, hbound⟩ : Summable (fun v => mass v cap) ∧
      (∑' v, mass v cap) ≤ Broot := hmass pin
  have hmass₀ (v : Fin m → JetLeg × (ℤ × ℤ)) : 0 ≤ mass v c := by
    unfold mass jetPositionWeight jetKernelOneStepLineWeight
    positivity
  have hmass_le (v : Fin m → JetLeg × (ℤ × ℤ)) : mass v c ≤ mass v cap := by
    unfold mass jetPositionWeight jetKernelOneStepLineWeight
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (show κ + c ≤ κ + cap by linarith) (Real.sqrt_nonneg _))
  have habs := hsum.of_nonneg_of_le hmass₀ hmass_le
  exact hdefect Γ P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost hstop A B hJ hA hB
    Λ hΛ hsumLine hline a root pivot degree hlen heven col ρ hρ bulk hbulk marked Broot
    habs ((habs.tsum_le_tsum hmass_le hsum).trans hbound)

end TiltedIsing.Impl.Transfer

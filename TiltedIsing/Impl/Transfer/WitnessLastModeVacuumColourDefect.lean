-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDatumSum
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPinnedSum
import Mathlib.Tactic

/-! # Signed comparison for a fixed colour of a periodized vacuum datum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A pinned vacuum coefficient at prescribed complete degrees and
colours on the periodized bulk chart differs from its planar coefficient
by the winding envelope times its bulk row masses. The Gram normalization
and both factorials are the ones in the actual grid expansion
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_periodizedVacuumColour_defect_le
    (κ b cstar Imax : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ Imax)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ),
        (∀ z, ‖θ z‖ = 1) →
        let τ := finiteVolumeBBFFlavorTwist p θ
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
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
        ∀ (ρ : ℝ) (hρ : 0 < ρ), 0 < cGram →
          4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 →
        ∀ {r q n : ℕ}, n = 0 → ∀ (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
          (heven : ∀ i, Even (degree i + 2))
          (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
          (bulk : Fin (r + 1) → JetKernel p)
          (hbulk : ∀ i, (bulk i).FiniteAt (κ + c) ρ s)
          (hfinite : ∀ i, (bulk i).FiniteAt κ ρ s)
          (hs : 0 < s),
        let χ := fun x : JetLeg => if x.1.val % 2 = 0 then
          (τ (infraredLabelFlavor x.1))⁻¹ else τ (infraredLabelFlavor x.1)
        let phase (m : ℕ) (α : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) :=
          (χ (α j.succ)).compAddMonoidHom Γ.subtype
        ∀ hphase : ∀ m α j γ, ‖phase m α j γ‖ = 1,
        let u := fun i => (bulk i).periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs (hfinite i)
        let V (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
            (x : Fin (a.words i).length → ℤ × ℤ) :=
          witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
            (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)
        let M (i : Fin (r + 1)) :=
          (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
            ((bulk i).maskedDegreeNorm (κ + c) s (degree i)
              (jetKernelOneStepWordColorMask (col i))).toReal
        let X := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0}
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : X => jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => z.val (Fin.castAdd n j))
        let C₀ := fun z : X => jetKernelOneStepCovariance G (fun j => z.val (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let Z := {z : Fin (q + q + n) → JetLeg × Q[Γ] //
          (z ((a.words root).get (pivot root))).2 = 0}
        let Jz (z : Z) := jetKernelOneStepCovariance J (fun j => z.val (Fin.castAdd n j))
        let U (z : Z) (i : Fin (r + 1)) :=
          let l (j : Fin (degree i + 2)) :=
            z.val ((a.words i).get ((finCongr (hlen i)).symm j))
          ((degree i + 2).factorial : ℂ)⁻¹ *
            finiteVolumeBBFRescaledInput Γ τ κ s (u i) (degree i) (col i)
              (fun j => (l j).1) (fun j => (l j).2)
        let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
        let torus (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
          ∑ z : Z, factor * ((∏ i, U z i) * renormalizedVertexBBFChannel a (Jz z) h.1.val h.2.val)
        let planar (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
          ∑' z : X, (factor * (a.wickSign * (contractionHistorySign h.2.val : ℂ))) *
            jetKernelOneStepInputProduct a V z.val *
              (contractionCovarianceProduct (C₀ z) h.2.val * I h (C₀ z))
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        ‖(∑ h, torus h) - ∑ h, planar h‖ ≤
          s ^ 2 * W * (∏ i, M i) * witnessLastModeVacuumBranching Λ r := by
  obtain ⟨K, c, hK, hc, hcle, hdatum⟩ :=
    witnessLastMode_liftedVacuumDatum_defect_le κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline ρ hρ hGram hreserve
    r q n hn a root pivot degree hlen heven col bulk hbulk hfinite hs χ phase hphase u
    V M X proj C C₀ I Z Jz U factor torus planar W
  subst n
  have h := hdatum D hD Γ P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB Λ hΛ hsum hline ρ hρ a root pivot degree hlen heven col bulk hbulk
  let defect (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
    jetKernelOneStepInputProduct a V z.val *
      (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))
  have hW : 0 ≤ W :=
    mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_right _ _)) (Real.exp_pos _).le
  have hM (i : Fin (r + 1)) : 0 ≤ M i := by dsimp [M]; positivity
  apply witnessLastMode_vacuumDatumSum_sub_le_of_liftedDefect a ρ cGram Λ s W hρ
    hGram.le hΛ hW hreserve M hM torus planar defect h.1 h.2
  intro history
  have hm' : jetWickAdaptedRadius D k < Real.pi := by
    unfold jetWickAdaptedRadius
    exact (mul_le_mul_of_nonneg_left (by linarith : 2 * s ≤ 4 * s) (norm_nonneg _)).trans_lt hm
  have hpin := witnessLastMode_vacuumPinnedSum_sub_eq_liftSum_of_periodized
    Γ θ hθ D k κ ρ c₁ cΓ cGram g hm' hg hcost hκ.le hρ hs a degree hlen heven col
    bulk hfinite history root pivot hphase
  have hG (l m : JetLeg × (ℤ × ℤ)) :
      G l m = τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
          (l.1, l.2 - m.2) (m.1, 0) := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, sub_zero]
  have hC₀ (z : X) :
      C₀ z = jetKernelOneStepCovariance
        (fun l m : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
          jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
            (l.1, l.2 - m.2) (m.1, 0)) (fun j => z.val (Fin.castAdd 0 j)) := by
    exact congrArg (fun covariance =>
      jetKernelOneStepCovariance covariance (fun j => z.val (Fin.castAdd 0 j)))
      (funext fun l => funext fun m => hG l m)
  let C₀' (z : X) := jetKernelOneStepCovariance
    (fun l m : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
        (l.1, l.2 - m.2) (m.1, 0)) (fun j => z.val (Fin.castAdd 0 j))
  let sign : ℂ := a.wickSign * (contractionHistorySign history.2.val : ℂ)
  have heq := hpin.2.2
  change torus history -
      (∑' z : X, factor * sign * jetKernelOneStepInputProduct a V z.val *
        (contractionCovarianceProduct (C₀' z) history.2.val * I history (C₀' z))) =
    ∑' z : X, factor * sign * jetKernelOneStepInputProduct a V z.val *
      (contractionCovarianceProduct (C₀' z) history.2.val *
        (I history (C z) - I history (C₀' z))) at heq
  have hcov (z : X) : C₀' z = C₀ z := (hC₀ z).symm
  simpa only [hcov, planar, defect, sign, factor, mul_assoc] using heq

end TiltedIsing.Impl.Transfer

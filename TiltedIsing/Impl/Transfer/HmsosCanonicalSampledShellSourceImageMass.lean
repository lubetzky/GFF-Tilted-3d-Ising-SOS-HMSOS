-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTreeImages
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellHistoryDefect
import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
import Mathlib.Tactic

/-! # The absolute nonzero-source-image mass at a selected shell history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem shell_sourceImage_childWeight
    {V : Type*} [DecidableEq V] (pins : Finset V) (i : V)
    {m n : ℕ} (src : Fin m → ℤ × ℤ) (field : Fin n → ℤ × ℤ)
    (t : ℤ × ℤ) (hm : i ∉ pins → m = 0) (c s : ℝ) :
    jetPositionWeight c s
      (Fin.append (fun j => src j + (if i ∈ pins then t else 0)) (fun j => field j + t)) =
        jetPositionWeight c s (Fin.append src field) := by
  have he : Fin.append (fun j => src j + (if i ∈ pins then t else 0)) (fun j => field j + t) =
      fun j => Fin.append src field j + t := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Fin.append_left]
      by_cases hi : i ∈ pins
      · simp only [ite_eq_left hi]
      · exact (Nat.not_lt_zero k.val ((hm hi) ▸ k.isLt)).elim
    · simp only [Fin.append_right]
  rw [he, jetPositionWeight, jetPositionDiameter_translate]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For one selected history all nonzero source images are paid by
the physical spatial reserve. Pulling back to the original endpoint
anchors leaves exactly one diameter weight per endpoint. Summing
the tree periods then uses the actual normalized quotient line
envelopes without adding a torus-volume factor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceImages_mass_le_of_quotientGram
    (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ)
    {b N c : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N) (hc : 0 ≤ c)
    (hshape : ∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u))
    (D : AdaptedInfraredCutoffData) (k : ℕ) (c₁ cΓ cGram : ℝ) (hcGram : 0 < cGram)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k c c₁ cΓ g)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (hpos : ∀ i ∈ pins, 0 < m i) (hzero : ∀ i ∉ pins, m i = 0)
    (hsrc : ∀ v ∈ pins, ∀ (j : Fin (m v)) (l : Fin (m root)),
      ‖rgIntegerDisplacement (src v j - src root l)‖ ≤ b * N / (2 * Real.sqrt 2))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : Fin q → H) (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (coeff : ℂ) :
    let s := infraredScale D.shell k
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
    let J (i j : Fin q) := ⟪A i, B j⟫_ℂ
    let I := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex J t h.2.val).det
    let E := {η : Fin (r + 1) → Γ // η root = 0}
    let x (η : E) (j : Fin (q + q + n)) := (z j).2 + (η.val (a.owner j)).val
    let C (η : E) := jetKernelOneStepCovariance G
      (fun j => ((z (Fin.castAdd n j)).1, x η (Fin.castAdd n j)))
    let row (η : E) := if ∃ v ∈ pins, η.val v ≠ 0 then
      coeff * (contractionCovarianceProduct (C η) h.2.val * I) else 0
    let bl := jetKernelOneStepParentBlackSlot a h root
    let wh := jetKernelOneStepParentWhiteSlot a h root
    Summable (fun η => ‖row η‖) ∧
      (∑' η, ‖row η‖) ≤ Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2)))) *
        (‖coeff‖ * (∏ i, jetPositionWeight c s (Fin.append (src i) (fun j => (z ((a.words i).get j)).2))) *
          ∏ v, hmsosSampledShell_unitImageEnvelope Γ g s cGram c (z (bl v)).1 (z (wh v)).1
            (((z (bl v)).2 - (z (wh v)).2 : ℤ × ℤ) : Q[Γ])) := by
  classical
  intro s G J I E x C row bl wh
  obtain ⟨S⟩ := hg.1.2
  let L (p : {v : Fin (r + 1) // v ≠ root}) (d : ℤ × ℤ) :=
    ‖τ (infraredLabelFlavor (z (bl p)).1.1) d *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
        ((z (bl p)).1, d) ((z (wh p)).1, 0)‖ * jetKernelOneStepLineWeight c s d
  let dist (η : E) (p : {v : Fin (r + 1) // v ≠ root}) := x η (bl p) - x η (wh p)
  let F (η : E) := ∏ p, L p (dist η p)
  let R := Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2))))
  let M := ‖coeff‖ * ∏ i, jetPositionWeight c s
    (Fin.append (src i) (fun j => (z ((a.words i).get j)).2))
  have hM : 0 ≤ M := by dsimp only [M, jetPositionWeight]; positivity
  have hF (η : E) : 0 ≤ F η := by dsimp only [F, L, jetKernelOneStepLineWeight]; positivity
  obtain ⟨hS, hm⟩ := hmsosSampledShell_selectedTree_imageMass_le Γ D k c c₁ cΓ cGram hcGram
    τ hτ g hg a h root z
  have he (η : E) :
      F η = ∏ p : {v : Fin (r + 1) // v ≠ root}, L p
        ((z (bl p)).2 - (z (wh p)).2 +
          (η.val (a.owner (bl p)) - η.val (a.owner (wh p))).val) := by
    apply Finset.prod_congr rfl
    intro p _
    congr 1
    change _ + _ - (_ + _) = _ + (_ - _)
    abel
  have hS' : Summable F := hS.congr (fun η => (he η).symm)
  have hmajor (η : E) : ‖row η‖ ≤ (R * M) * F η := by
    by_cases hη : ∃ v ∈ pins, η.val v ≠ 0
    · obtain ⟨v, hv, hvη⟩ := hη
      have hwind : ∃ u ∈ pins, η.val u ≠ 0 := ⟨v, hv, hvη⟩
      let δ (i : Fin (r + 1)) := if i ∈ pins then η.val i else 0
      have hδroot : δ root = 0 := by simp [δ, hroot, η.property]
      have hδv : δ v ≠ 0 := by simpa only [δ, ite_eq_left hv] using hvη
      let j : Fin (m v) := ⟨0, hpos v hv⟩
      let l : Fin (m root) := ⟨0, hpos root hroot⟩
      have hx := hmsosSampledShell_sourceImageHistory_le_of_quotientGram Γ P
        hb hN hshape hc S.scale_pos.le a h root (x η) m src δ hδroot v hδv j l (hsrc v hv j l)
        A B hA hB coeff (C η)
      change ‖coeff * (contractionCovarianceProduct (C η) h.2.val * I)‖ ≤
        R * (‖coeff‖ * ‖contractionCovarianceProduct (C η) h.2.val‖ *
          hmsosSampledShell_liftWeight a h (x η) m (fun i u => src i u + (δ i).val) c s) at hx
      simp only [row, ite_eq_left hwind]
      refine hx.trans_eq ?_
      have hpos' (i : Fin (r + 1)) (u : Fin (a.words i).length) :
          x η ((a.words i).get u) = (z ((a.words i).get u)).2 + (η.val i).val := by
        simp only [x]
        rw [a.support i _ (List.get_mem _ _)]
      have hweight (i : Fin (r + 1)) :
          jetPositionWeight c s (Fin.append (fun u => src i u + (δ i).val)
            (fun u => x η ((a.words i).get u))) =
              jetPositionWeight c s (Fin.append (src i) (fun u => (z ((a.words i).get u)).2)) := by
        simp_rw [hpos']
        have hδ (i : Fin (r + 1)) :
            (δ i).val = if i ∈ pins then (η.val i).val else 0 := by
          by_cases h : i ∈ pins <;> simp [δ, h]
        rw [hδ]
        exact shell_sourceImage_childWeight pins i (src i) _ _ (hzero i) c s
      have hprod : ‖contractionCovarianceProduct (C η) h.2.val‖ *
          (∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight c s
            (x η (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))) -
              x η (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j))))) = F η := by
        rw [jetKernelOneStep_history_covariance_prod, norm_prod, ← Finset.prod_mul_distrib]
        rw [← Equiv.prod_comp (jetKernelOneStepParentLineIndex h.1.val h.1.property root)]
        apply Finset.prod_congr rfl
        intro p _
        simp only [F, L, dist, C, bl, wh, jetKernelOneStepParentBlackSlot,
          jetKernelOneStepParentWhiteSlot, jetKernelOneStepCovariance,
          G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
          jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, sub_zero]
      unfold hmsosSampledShell_liftWeight
      simp_rw [hweight, ← hprod]
      dsimp only [M]
      ring
    · simp only [row, ite_eq_right hη, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hM) (hF η)
  have hMS := hS'.mul_left (R * M)
  have hrow := hMS.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
  refine ⟨hrow, (hrow.tsum_le_tsum hmajor hMS).trans ?_⟩
  rw [tsum_mul_left]
  have hm' := (tsum_congr he).trans_le hm
  refine (mul_le_mul_of_nonneg_left hm' (mul_nonneg (Real.exp_pos _).le hM)).trans_eq ?_
  dsimp only [M, R, s, bl, wh]
  ring

end TiltedIsing.Impl.Transfer

end

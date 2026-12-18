-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumWordLift
import TiltedIsing.Impl.Transfer.WitnessEndpointSummedDefect
import Mathlib.Tactic

/-! # Summing fully integrated shell words at fixed degree and colour -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- At fixed complete degrees, colours and compatible history, summing the
actual normalized vacuum term over pinned quotient words gives its
pinned planar amplitude plus the signed residual difference. The two
sums over lifts are absolutely convergent. Both the volume factor and
the remaining order sum sit outside this per-history identity
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_vacuumPinnedSum_sub_eq_liftSum_of_periodized
    {p : Fin 2 → ℝ × ℝ} (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ v, ‖θ v‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ ρ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < infraredScale D.shell k)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, Even (degree i + 2))
    (b : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, (V i).FiniteAt κ ρ (infraredScale D.shell k))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (m : ℕ) (α : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ m α j γ, ‖phase m α j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let e := fun i => finCongr (hlen i)
    let X := {v : Fin (q + q + 0) → JetLeg × (ℤ × ℤ) // (v ((a.words root).get (pivot root))).2 = 0}
    let Z := {z : Fin (q + q + 0) → JetLeg × Q[Γ] // (z ((a.words root).get (pivot root))).2 = 0}
    let project (v : X) : Z := ⟨(fun l => (l.1, (l.2 : Q[Γ]))) ∘ v.val, by
      change ((v.val ((a.words root).get (pivot root))).2 : Q[Γ]) = 0
      rw [v.property]
      rfl⟩
    let J (z : Z) := jetKernelOneStepCovariance
      (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)) (fun j => z.val (Fin.castAdd 0 j))
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      let v := l.2 - m.2
      τ (infraredLabelFlavor l.1.1) v *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0)
    let C (v : X) := jetKernelOneStepCovariance G (fun j => v.val (Fin.castAdd 0 j))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let normalization := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    let coeff := normalization * (a.wickSign * (contractionHistorySign h.2.val : ℂ))
    let U (z : Z) (i : Fin (r + 1)) :=
      let l (j : Fin (degree i + 2)) := z.val ((a.words i).get ((e i).symm j))
      ((degree i + 2).factorial : ℂ)⁻¹ *
        finiteVolumeBBFRescaledInput Γ τ κ s (u i) (degree i) (b i)
          (fun j => (l j).1) (fun j => (l j).2)
    let W (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
        (v : Fin (a.words i).length → ℤ × ℤ) :=
      witnessLastModeLiftedVacuumRow (V i) θ ρ s (degree i) (b i)
        (l ∘ (e i).symm) (v ∘ (e i).symm)
    let torus (z : Z) :=
      normalization * ((∏ i, U z i) * renormalizedVertexBBFChannel a (J z) h.1.val h.2.val)
    let planar (v : X) := coeff * jetKernelOneStepInputProduct a W v.val *
      (contractionCovarianceProduct (C v) h.2.val * I (C v))
    let defect (v : X) := coeff * jetKernelOneStepInputProduct a W v.val *
      (contractionCovarianceProduct (C v) h.2.val * (I (J (project v)) - I (C v)))
    Summable (fun v => ‖planar v‖) ∧ Summable (fun v => ‖defect v‖) ∧
      (∑ z, torus z) - (∑' v, planar v) = ∑' v, defect v := by
  intro s τ χ phase hphase u e X Z project J G C I normalization coeff U W torus planar defect
  let liftCarrier (z : Z) := {v : X //
    (fun l => (l.1, (l.2 : Q[Γ]))) ∘ v.val = z.val}
  let E (z : Z) : {v : X // project v = z} ≃ liftCarrier z :=
    { toFun := fun v => ⟨v.val, congrArg Subtype.val v.property⟩
      invFun := fun v => ⟨v.val, Subtype.ext v.property⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun v => Subtype.ext rfl }
  have hchannel (z : Z) :
      Summable (fun v : {v : X // project v = z} => ‖planar v.val‖) ∧
      Summable (fun v : {v : X // project v = z} => ‖defect v.val‖) ∧
      torus z - (∑' v : {v : X // project v = z}, planar v.val) =
        ∑' v : {v : X // project v = z}, defect v.val := by
    have hsur (i : Fin (r + 1)) :
        ∃ v : ℤ × ℤ, (v : Q[Γ]) = (z.val ((a.words i).get (pivot i))).2 :=
      QuotientAddGroup.mk_surjective _
    choose b₀ hb₀ using hsur
    let base : {v : Fin (r + 1) → ℤ × ℤ // v root = 0} :=
      ⟨fun i => if i = root then 0 else b₀ i, by simp⟩
    have hbase (i : Fin (r + 1)) :
        (base.val i : Q[Γ]) = (z.val ((a.words i).get (pivot i))).2 := by
      by_cases hi : i = root
      · subst i
        simpa [base] using z.property.symm
      · simpa only [base, if_neg hi] using hb₀ i
    obtain ⟨hp, hd, hdiff⟩ := witnessLastMode_vacuumWord_sub_eq_liftSum_of_periodized
      Γ θ hθ D k κ ρ c₁ cΓ cGram g hm hg hcost hκ hρ hs a degree hlen heven b V hV h
      root pivot z base hbase hphase
    have he (v : liftCarrier z) : project v.val = z := Subtype.ext v.property
    have hp' : Summable (fun v : liftCarrier z => ‖planar v.val‖) := hp
    have hd' : Summable (fun v : liftCarrier z => ‖defect v.val‖) := by
      simp only [defect, he]
      exact hd
    refine ⟨(E z).symm.summable_iff.mp hp', (E z).symm.summable_iff.mp hd', ?_⟩
    rw [← (E z).symm.tsum_eq (fun v => planar v.val),
      ← (E z).symm.tsum_eq (fun v => defect v.val)]
    change torus z - (∑' v : liftCarrier z, planar v.val) = ∑' v : liftCarrier z, defect v.val
    simp only [defect, he]
    exact hdiff
  let P := Equiv.sigmaFiberEquiv project
  have hp : Summable (fun v => ‖planar v‖) := P.summable_iff.mp
    ((summable_sigma_of_nonneg (fun v => norm_nonneg (planar (P v)))).mpr
      ⟨fun z => (hchannel z).1, Summable.of_finite⟩)
  let F (v : Σ z : Z, {v : X // project v = z}) := planar v.2.val
  have hF : Summable F := (P.summable_iff.mpr hp.of_norm : Summable (planar ∘ P))
  have hpSum : (∑' v, planar v) = ∑ z : Z, ∑' v : {v : X // project v = z}, planar v.val :=
    calc
      _ = ∑' v, F v := (P.tsum_eq planar).symm
      _ = _ := by simpa only [F, tsum_fintype] using hF.tsum_sigma
  have hd := witnessEndpoint_sum_signedDefect_of_fibers project (fun _ => 1) torus planar defect
    (fun z => (hchannel z).2.1) (fun z => (hchannel z).2.2)
  refine ⟨hp, ?_, ?_⟩
  · simpa only [one_mul] using hd.1
  · rw [hpSum, ← Finset.sum_sub_distrib]
    simpa only [one_mul] using hd.2

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPinnedLift
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumLiftedRows
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # Signed lifts of the normalized complete vacuum word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The fully integrated BBF channel consists of its signed tree factor
and its residual integral. The exterior projection in degree zero is
the coefficient of the unit. -/
theorem witnessLastMode_vacuumChannel_eq_signedIntegral
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (J : Matrix (Fin q) (Fin q) ℂ)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    renormalizedVertexBBFChannel a J h.1.val h.2.val =
      (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
        (contractionCovarianceProduct J h.2.val *
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex J t h.2.val).det) := by
  have hcoord : (monomialBasis 0).coord (renormalizedExternalMonomial 0)
      (ExteriorAlgebra.ιMulti ℂ 0 (renormalizedExternalVectors 0)) = 1 := by
    have hempty : renormalizedExternalMonomial 0 = ∅ := by
      ext i
      exact Fin.elim0 i
    rw [hempty,
      ExteriorAlgebra.ιMulti_zero_apply, ← monomialBasis_empty 0, Module.Basis.coord_apply]
    simp
  unfold renormalizedVertexBBFChannel
  rw [hcoord, mul_one, mul_assoc]

/-- A fully integrated word from a periodized chart has a signed
torus-minus-planar comparison at every compatible history. Both the
logarithmic factorial and the Gram-to-physical factor multiply the
two residual integrals in the same way (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_vacuumWord_sub_eq_liftSum_of_periodized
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
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (z : {z : Fin (q + q + 0) → JetLeg × Q[Γ] //
      (z ((a.words root).get (pivot root))).2 = 0})
    (base : {base : Fin (r + 1) → ℤ × ℤ // base root = 0})
    (hbase : ∀ i, (base.val i : Q[Γ]) = (z.val ((a.words i).get (pivot i))).2) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (m : ℕ) (α : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) =>
      (χ (α j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ m α j γ, ‖phase m α j γ‖ = 1,
    let u := fun i => (V i).periodizedChart Γ phase hphase κ ρ s hκ hρ hs (hV i)
    let e := fun i => finCongr (hlen i)
    let α (i : Fin (r + 1)) (j : Fin (degree i + 2)) :=
      (z.val ((a.words i).get ((e i).symm j))).1
    let x (i : Fin (r + 1)) (j : Fin (degree i + 2)) :=
      (z.val ((a.words i).get ((e i).symm j))).2
    let U := fun i => ((degree i + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFRescaledInput Γ τ κ s (u i) (degree i) (b i) (α i) (x i)
    let W := fun i l v => witnessLastModeLiftedVacuumRow (V i) θ ρ s (degree i) (b i)
      (l ∘ (e i).symm) (v ∘ (e i).symm)
    let J := jetKernelOneStepCovariance
      (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)) (fun j => z.val (Fin.castAdd 0 j))
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      let v := l.2 - m.2
      τ (infraredLabelFlavor l.1.1) v *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0)
    let X := {w : {w : Fin (q + q + 0) → JetLeg × (ℤ × ℤ) //
      (w ((a.words root).get (pivot root))).2 = 0} //
        (fun l => (l.1, (l.2 : Q[Γ]))) ∘ w.val = z.val}
    let C (w : X) := jetKernelOneStepCovariance G (fun j => w.val.val (Fin.castAdd 0 j))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let normalization := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    let coefficient := normalization * (a.wickSign * (contractionHistorySign h.2.val : ℂ))
    let planar (w : X) := coefficient * jetKernelOneStepInputProduct a W w.val.val *
      (contractionCovarianceProduct (C w) h.2.val * I (C w))
    let defect (w : X) := coefficient * jetKernelOneStepInputProduct a W w.val.val *
      (contractionCovarianceProduct (C w) h.2.val * (I J - I (C w)))
    Summable (fun w => ‖planar w‖) ∧ Summable (fun w => ‖defect w‖) ∧
      normalization * ((∏ i, U i) * renormalizedVertexBBFChannel a J h.1.val h.2.val) -
        (∑' w, planar w) = ∑' w, defect w := by
  intro s τ χ phase hphase u e α x U W J G X C I normalization coefficient planar defect
  have ht (w : Fin 2) (v : ℤ × ℤ) : ‖τ w v‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) v * θ v‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hW (i) (l : Fin (a.words i).length → JetLeg) (v : Fin (a.words i).length → ℤ × ℤ) t :
      W i l (fun j => v j + t) = W i l v :=
    witnessLastModeLiftedVacuumRow_translate (V i) θ ρ s (degree i) (b i)
      (l ∘ (e i).symm) (v ∘ (e i).symm) t
  let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → ℤ × ℤ //
    y (pivot i) = 0 ∧ ∀ j, (y j : Q[Γ]) =
      (z.val ((a.words i).get j)).2 - (z.val ((a.words i).get (pivot i))).2}
  let Y₁ (i : Fin (r + 1)) := {y : Fin (degree i + 2) → ℤ × ℤ //
    y (e i (pivot i)) = 0 ∧ ∀ j, (y j : Q[Γ]) = x i j - x i (e i (pivot i))}
  let E (i : Fin (r + 1)) : Y i ≃ Y₁ i :=
    { toFun := fun y => ⟨y.val ∘ (e i).symm, by
        refine ⟨?_, ?_⟩
        · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using y.property.1
        · intro j
          simpa only [x, Function.comp_apply, Equiv.symm_apply_apply] using y.property.2 ((e i).symm j)⟩
      invFun := fun y => ⟨y.val ∘ e i, by
        refine ⟨y.property.1, ?_⟩
        intro j
        simpa only [x, Function.comp_apply, Equiv.symm_apply_apply] using y.property.2 (e i j)⟩
      left_inv := fun y => Subtype.ext (funext fun j => by simp)
      right_inv := fun y => Subtype.ext (funext fun j => by simp) }
  let F (i : Fin (r + 1)) (y : Y i) := W i (fun j => (z.val ((a.words i).get j)).1) y.val
  have hrows (i : Fin (r + 1)) :
      Summable (fun y => ‖F i y‖) ∧ HasSum (F i) (U i) := by
    obtain ⟨hab, hsum⟩ := witnessLastMode_liftedVacuumRow_hasSum_at_pivot
      (V i) Γ θ hθ κ ρ s hκ hρ hs (hV i) (degree i) (heven i) (b i) (α i) (x i)
      (e i (pivot i)) hphase
    exact ⟨(E i).symm.summable_iff.mp (show Summable (fun y : Y₁ i => ‖F i ((E i).symm y)‖) from by
        convert hab using 2
        simp [F, W, E, α, Function.comp_def]),
      (E i).symm.hasSum_iff.mp (show HasSum (fun y : Y₁ i => F i ((E i).symm y)) (U i) from by
        convert hsum using 2
        simp [F, W, E, α, Function.comp_def])⟩
  have hcase := witnessLastMode_pinnedTree_sub_eq_liftSum Γ τ ht D k κ c₁ cΓ cGram g hm hg
    hcost a h root pivot z base hbase W hW U coefficient (fun i => (hrows i).1) (fun i => (hrows i).2)
  rcases hcase with ⟨hp, hd, he⟩
  refine ⟨hp, hd, ?_⟩
  rw [witnessLastMode_vacuumChannel_eq_signedIntegral]
  have he' : coefficient * ((∏ i, U i) * (contractionCovarianceProduct J h.2.val * I J)) -
      (∑' w, planar w) = ∑' w, defect w := he
  rw [← he']
  dsimp only [coefficient, I]
  ring

end TiltedIsing.Impl.Transfer

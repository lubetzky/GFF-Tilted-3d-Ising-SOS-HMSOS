-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedChannelLifts

/-! # Separate the principal and nonprincipal signed Wick lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledMixed_tsum_splitImage {X Y : Type*} (zeroImage : Y)
    (f : X × Y → ℂ) (principal : X → ℂ) (long : X × {y : Y // y ≠ zeroImage} → ℂ)
    (hPrincipal : ∀ x, f (x, zeroImage) = principal x)
    (hLong : ∀ v, f (v.1, v.2.val) = long v) (hf : Summable (fun v => ‖f v‖)) :
    Summable (fun x => ‖principal x‖) ∧ Summable (fun v => ‖long v‖) ∧
      (∑' v, f v) = (∑' x, principal x) + ∑' v, long v := by
  let S : Set (X × Y) := {v | v.2 = zeroImage}
  let e₀ : X ≃ S :=
    ⟨fun x => ⟨(x, zeroImage), rfl⟩, fun v => v.val.1, fun _ => rfl,
      fun v => Subtype.ext (Prod.ext rfl v.property.symm)⟩
  let e₁ : (X × {y : Y // y ≠ zeroImage}) ≃ (Sᶜ : Set (X × Y)) :=
    ⟨fun v => ⟨(v.1, v.2.val), v.2.property⟩, fun v => (v.val.1, ⟨v.val.2, v.property⟩),
      fun _ => rfl, fun _ => rfl⟩
  have h₀ (x : X) : f (e₀ x).val = principal x := hPrincipal x
  have h₁ (v : X × {y : Y // y ≠ zeroImage}) : f (e₁ v).val = long v := hLong v
  have hn₀ : Summable (fun v : S => ‖f v.val‖) := hf.subtype S
  have hn₁ : Summable (fun v : (Sᶜ : Set (X × Y)) => ‖f v.val‖) := hf.subtype Sᶜ
  refine ⟨(e₀.summable_iff.mpr hn₀).congr (fun x => congrArg norm (h₀ x)),
    (e₁.summable_iff.mpr hn₁).congr (fun v => congrArg norm (h₁ v)), ?_⟩
  calc
    _ = (∑' v : S, f v.val) + ∑' v : (Sᶜ : Set (X × Y)), f v.val :=
      (hf.of_norm.tsum_subtype_add_tsum_subtype_compl S).symm
    _ = _ := congrArg₂ (· + ·)
      ((e₀.tsum_eq (fun v : S => f v.val)).symm.trans (tsum_congr h₀))
      ((e₁.tsum_eq (fun v : (Sᶜ : Set (X × Y)) => f v.val)).symm.trans (tsum_congr h₁))

/-- The signed difference of an actual quotient Wick channel and its
planar channel splits into the zero-image cofactor difference and the
nonzero source-image lift sum. Both sums converge absolutely on the
same complete occurrence fibre (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridChannel_split_principal_and_long
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hc : 0 < cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Q[Γ])
    (hblack : ∀ i : Fin q, (α (Fin.castAdd n (Fin.castAdd q i))).1.val % 2 = 0)
    (hwhite : ∀ i : Fin q, (α (Fin.castAdd n (Fin.natAdd q i))).1.val % 2 = 1)
    (b : Fin (r + 1) → ℤ × ℤ) (hb : ∀ i, (b i : Q[Γ]) = x ((a.words i).get (pivot i)))
    (U S : (i : Fin (r + 1)) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hU : ∀ i y t, U i (fun j => y j + t) = U i y)
    (coeff : ℂ) (value : Fin (r + 1) → ℂ) :
    let W := {z : Fin (q + q + n) → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      ∀ i ∉ pins, z ((a.words i).get (pivot i)) = b i}
    let baseline (z : W) := ∏ i, (if i ∈ pins then S i else U i) (fun j => z.val ((a.words i).get j))
    Summable (fun z => ‖baseline z‖) → HasSum baseline (∏ i, value i) →
    let s := infraredScale D.shell k
    let L (i : Fin q) := (α (Fin.castAdd n (Fin.castAdd q i)), x (Fin.castAdd n (Fin.castAdd q i)))
    let R (j : Fin q) := (α (Fin.castAdd n (Fin.natAdd q j)), x (Fin.castAdd n (Fin.natAdd q j)))
    let Cgrid : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (L i)) (finiteVolumeBBFSiteLeg Γ (R j))
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun j => (α (Fin.castAdd n j), x (Fin.castAdd n j)))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let C (z : Fin (q + q + n) → ℤ × ℤ) :=
      jetKernelOneStepCovariance G (fun j => (α (Fin.castAdd n j), z (Fin.castAdd n j)))
    let X := {z : Fin (q + q + n) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}
    let Y := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let zeroImage : Y := ⟨0, rfl, fun _ _ => rfl⟩
    let djet := (∑ i, (L i).1.2.order) + ∑ j, (R j).1.2.order
    let factor := coeff * ((cGram * s : ℝ) : ℂ) ^ q * (s : ℂ) ^ djet
    let ends (v : X × Y) := ∏ i, if i ∈ pins then
        S i (fun j => v.1.val ((a.words i).get j) - (v.2.val i).val)
      else U i (fun j => v.1.val ((a.words i).get j))
    let lines (z : X) := contractionCovarianceProduct (C z.val) h.2.val
    let planar (z : X) := (factor * sourceRGWickHistorySign a h * ends (z, zeroImage)) *
      (lines z * I (C z.val))
    let principal (z : X) := (factor * sourceRGWickHistorySign a h * ends (z, zeroImage)) *
      (lines z * (I J - I (C z.val)))
    let long (v : X × {y : Y // y ≠ zeroImage}) :=
      (factor * sourceRGWickHistorySign a h * ends (v.1, v.2.val)) * (lines v.1 * I J)
    Summable (fun z => ‖planar z‖) ∧ Summable (fun z => ‖principal z‖) ∧
    Summable (fun v => ‖long v‖) ∧
      (coeff * ∏ i, value i) * renormalizedVertexBBFChannel a Cgrid h.1.val h.2.val - (∑' z, planar z) =
        (∑' z, principal z) + ∑' v, long v := by
  intro W baseline hBase hBaseSum s L R Cgrid G J I C X Y zeroImage djet factor ends lines planar principal long
  obtain ⟨hPlanar, hDefect, hSum⟩ := hmsosSampledShell_gridChannel_defect_hasSum_on_commonLifts
    Γ τ hτ D k κ c₁ cΓ cGram g hm hg hcost hc a h pins root hroot pivot α x hblack hwhite b hb
    U S hU coeff value hBase hBaseSum
  let row (z : X) (v : Y) (c : ℂ) := (factor * sourceRGWickHistorySign a h * ends (z, v)) * (lines z * c)
  let defect (v : X × Y) := row v.1 v.2 (if v.2 = zeroImage then I J - I (C v.1.val) else I J)
  have hPrincipal (z : X) : defect (z, zeroImage) = principal z :=
    congrArg (row z zeroImage) (ite_eq_left (Eq.refl zeroImage))
  have hLong (v : X × {y : Y // y ≠ zeroImage}) : defect (v.1, v.2.val) = long v :=
    congrArg (row v.1 v.2.val) (ite_eq_right v.2.property)
  have hAb : Summable (fun v => ‖defect v‖) := hDefect
  obtain ⟨hPSum, hLSum, hSplit⟩ :=
    sampledMixed_tsum_splitImage zeroImage defect principal long hPrincipal hLong hAb
  exact ⟨hPlanar, hPSum, hLSum, hSum.tsum_eq.symm.trans hSplit⟩

end TiltedIsing.Impl.Transfer

end

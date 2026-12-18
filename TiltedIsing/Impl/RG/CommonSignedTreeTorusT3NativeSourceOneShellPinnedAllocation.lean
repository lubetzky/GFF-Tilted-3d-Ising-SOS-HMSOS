-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedColorChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorSum
import Mathlib.Tactic

/-! # The physical defect for a fixed sourced allocation -/

public section

namespace TiltedIsing.Impl.RG

open Classical TiltedIsing.Impl.Transfer

local notation "Q[" Γ "]" => ((ℤ × ℤ) ⧸ Γ)

/-- Every sourced allocation uses the same lifted source word. -/
@[expose] def sourcedAllocationPositions {m : ℕ} (e : Fin m → ℤ × ℤ) :
    (b : Bool) → Fin (if b then m else 0) → ℤ × ℤ
  | false => Fin.elim0
  | true => e

/-- A fixed-degree quotient colour sum. The chart is encoded at `κ`
after decoding each child at the incoming weight `κIn`. -/
@[expose] noncomputable def sourcedBBFReservedColorChartSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ])
    (κ κIn ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (dg : Fin (r + 1) → ℕ) (child : Fin (r + 1) → SourcedBBFChild Γ) : SourcedJetChart Γ :=
  ∑ b : {b // b ∈ Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))}, ∑ S, ∑ a,
    let d := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
    sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ d.nonconstant d.family J
      (fun i => (child i).kernel τ κIn s (d.degree i) (d.color i) (d.length i))

/-- At a common weight the reserved-decoding chart recovers the ordinary
quotient colour chart. -/
theorem sourcedBBFReservedColorChartSum_same
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (dg : Fin (r + 1) → ℕ) (child : Fin (r + 1) → SourcedBBFChild Γ) :
    sourcedBBFReservedColorChartSum Γ τ e κ κ ρ s cg hρ hs ζ J dg child =
      sourcedBBFColorChartSum Γ τ e κ ρ s cg hρ hs ζ J dg child := by
  simp only [sourcedBBFReservedColorChartSum, sourcedBBFColorChartSum, Fintype.sum_sigma,
    JetKernelOneStepColorDatum.sourcedChart]

/-- At a fixed degree vector, sum the periodized signed planar contractions
over exactly the finite selections and colours of the quotient chart. -/
@[expose] noncomputable def periodizedSourcedBBFColorChartSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r : ℕ} (e : Fin m → ℤ × ℤ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (κ ρ cg : ℝ) (hρ : 0 < ρ) (ζ : ℂ)
    (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows) (m₀ : ℕ)
    (dg : Fin (r + 1) → ℕ) (a : Fin (r + 1) → Bool) : SourcedJetChart Γ :=
  ∑ b : {b // b ∈ Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))}, ∑ S, ∑ c,
    (jetKernelOneStepDatumOfFiber (by omega) dg b.val S c).periodizedMixedChart Γ e D k g θ κ ρ cg hρ ζ
      (fun _ => V) (fun _ => F) (fun i => if a i then m₀ else 0)

private theorem mixedPinned_prod_partition {ι : Type*} [Fintype ι] [DecidableEq ι] (root : ι)
    (pinned : ι → Prop) [DecidablePred pinned] (M : ι → ℝ) (P Λ : ℝ)
    (pins : Finset {i : ι // i ≠ root}) (hpins : ∀ i, i ∈ pins ↔ pinned i.val) :
    ((∏ _ ∈ pins, P) * ∏ _ : {i : {i : ι // i ≠ root} // i ∉ pins}, Λ) * (∏ i, M i) =
      M root * ∏ j : {i : ι // i ≠ root}, (if pinned j.val then P else Λ) * M j.val := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite]
  have hPins : Finset.univ.filter (fun i : {i : ι // i ≠ root} => pinned i.val) = pins := by
    ext i
    simp [hpins]
  rw [hPins]
  have hRest : (∏ i : {i : ι // i ≠ root}, M i.val) =
      ∏ i ∈ Finset.univ.erase root, M i :=
    (Finset.prod_subtype _ (fun i => by simp) M).symm
  have hComp :
      (∏ _ : {i : {i : ι // i ≠ root} // i ∉ pins}, Λ) =
        ∏ _ ∈ Finset.univ.filter (fun i : {i : ι // i ≠ root} => ¬pinned i.val), Λ :=
    (Finset.prod_subtype (p := fun i : {i : ι // i ≠ root} => i ∉ pins)
      (Finset.univ.filter (fun i : {i : ι // i ≠ root} => ¬pinned i.val))
      (fun i => by simp [hpins]) (fun _ => Λ)).symm
  rw [hComp, ← Finset.prod_erase_mul _ M (Finset.mem_univ root), ← hRest]
  ring

/-- The physical comparison for a fixed degree vector and source allocation. The rooted sourced mass is charged
once. Every other source-bearing child pays its pinned line cost. -/
theorem sourceRGShellBounds_physicalMixedAllocation_sub_norm_le_of_pinnedNorm_uniform
    (H I lo κ c₁ cΓ a : ℝ) (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo)
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ L c factor : ℝ, 0 < L ∧ 0 < c ∧ 0 < factor ∧
      ∀ sites : Finset (ℤ × ℤ), ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ (T.scale : ℕ) →
      ∀ (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ),
      let s := infraredScale D.shell k
      let Γ := torusFirstStepModePeriodLattice T
      lo ≤ (T.scale : ℝ) * s → SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      ∀ (Krate Cp : ℝ), 0 ≤ Cp → κ + c + a * Real.sqrt (Real.sqrt 2) ≤ Krate →
      SourceRGShellBounds D k Krate c₁ cΓ g →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight Krate s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ), ζ ≠ 0 →
      ∀ {r m cap : ℕ} (e : Fin m → ℤ × ℤ) (hm : 0 < m) (he : ∀ j, e j ∈ sites)
        (V : JetKernel D.shell.p) (F : PlanarSourcedJetRows),
      planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let χ (a : JetLeg) := if a.1.val % 2 = 0 then
        (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
      let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (a j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hκIn : 0 ≤ κ + c) (hV : V.FiniteAt (κ + c) ρ s)
        (hphase : ∀ n a j γ, ‖phase n a j γ‖ = 1) (v : SourcedJetChart Γ),
      sourcedJetChartDecode Γ (fun j => (e j : Q[Γ])) 2 (κ + c) ρ s v =
        (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            F n a x) →
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let U := V.periodizedChart Γ phase hphase (κ + c) ρ s hκIn hρ hs hV
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
      let A := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
      let B := (5 / 4 : ℝ) * (Real.sqrt cg / ρ)
      let wR := max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * (T.scale : ℝ) / (4 * Real.sqrt 2))))
      let wS := Real.exp (-(c * Real.sqrt (s * ((T.scale : ℝ) / (8 * H)))))
      let P := s ^ 2 * ((Cp / cg) * factor)
      let Λ := c₁ / cg
      let M := fun j => ∑ b, sourcedMixedPlanarColorMass e V F (κ + c) ρ s j b
      let M₀ := fun j => ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ)
        V F (κ + c) ρ s j b
      ∀ (d : Fin (r + 1) → Fin cap) (b : Fin (r + 1) → Bool) (root : Fin (r + 1)),
      b root = true →
      ‖sourcedBBFReservedColorChartSum Γ τ (fun j => (e j : Q[Γ])) κ (κ + c) ρ s cg hρ hs ζ J
            (fun i => (d i).val) (fun i => if b i then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) -
          periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) b‖ ≤
        (wR + wS) * (jetKernelOneStepCountedBranching (fun i => (d i).val + 2) A B 1 *
          (M (d root).val * ∏ j : {j : Fin (r + 1) // j ≠ root},
            if b j.val then P * M (d j.val).val else Λ * M₀ (d j.val).val)) := by
  intro cg
  obtain ⟨L, c, factor, hL, hc, hFactor, hbound⟩ :=
    sourceRGShellBounds_physicalMixedColorChart_sub_norm_le_of_pinnedNorm_uniform H I lo κ c₁ cΓ a
      hH hI hlo hκ hc₁ hcΓ ha
  refine ⟨L, c, factor, hL, hc, hFactor, ?_⟩
  intro sites
  obtain ⟨N₀, hbound⟩ := hbound sites
  refine ⟨N₀, ?_⟩
  intro D hD T hT hN k g s Γ hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ r m cap e hm he V F hF
    τ χ phase hκIn hV hphase v hv hs U J A B wR wS P Λ M M₀ d b root hroot
  let mb (i : Fin (r + 1)) := if b i then m else 0
  let eb (i : Fin (r + 1)) : Fin (mb i) → ℤ × ℤ := sourcedAllocationPositions e (b i)
  have he' (t : Bool) : ∀ j, sourcedAllocationPositions e t j ∈ sites := by
    cases t
    · intro j
      exact Fin.elim0 j
    · exact he
  have hFb' (t : Bool) : (if t then m else 0) ≠ 0 →
      planarSourcedJetRowNorm (sourcedAllocationPositions e t) F 2 (κ + c) ρ s < ⊤ := by
    cases t
    · simp
    · exact fun _ => hF
  have hbroot : 0 < mb root := by simpa [mb, hroot] using hm
  have hRange (t : Bool) (ht : t = true) :
      Set.range e = Set.range (sourcedAllocationPositions e t) := by
    subst t
    rfl
  have hout : Set.range e ⊆ ⋃ i, Set.range (eb i) := by
    rw [hRange (b root) hroot]
    exact Set.subset_iUnion (fun i => Set.range (eb i)) root
  have hvb' (t : Bool) : (if t then m else 0) ≠ 0 →
      sourcedJetChartDecode Γ (fun j => (sourcedAllocationPositions e t j : Q[Γ])) 2 (κ + c) ρ s v =
        (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
          planarSourcedPeriodization Γ (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype)
            F n a x) := by
    cases t
    · exact fun h => (h rfl).elim
    · exact fun _ => hv
  have h := hbound D hD T hT hN k g hstop hg Krate Cp hCp hRate hShell hPoint θ hθ ρ hρ ζ hζ
    (fun i => (d i).val) (fun _ => V) mb eb (fun _ => F) (fun i => hFb' (b i)) (fun i => he' (b i)) root hbroot e hout hκIn (fun _ => hV)
    hphase (fun _ => v) (fun i => hvb' (b i))
  have hc (t : Bool) :
      (if (if t then m else 0) = 0 then SourcedBBFChild.bulk U
        else .sourced (if t then m else 0) (fun j => (sourcedAllocationPositions e t j : Q[Γ])) v) =
      (if t then .sourced m (fun j => (e j : Q[Γ])) v else .bulk U) := by
    cases t <;> simp [hm.ne', sourcedAllocationPositions]
  have hmass (t : Bool) (j : ℕ) :
      (∑ a, sourcedMixedPlanarColorMass (sourcedAllocationPositions e t) V F (κ + c) ρ s j a) =
        if t then M j else M₀ j := by
    cases t <;> rfl
  let pins := (Finset.univ : Finset {i : Fin (r + 1) // i ≠ root}).filter (fun i => mb i.val ≠ 0)
  change ‖(∑ b₀ : {b₀ // b₀ ∈ Fintype.piFinset (fun i => Finset.range ((d i).val + 2 + 1))}, ∑ S, ∑ a,
      let dat := jetKernelOneStepDatumOfFiber (by omega) (fun i => (d i).val) b₀.val S a
      sourcedBBFRescaledDatumChart Γ (fun j => (e j : Q[Γ])) κ ρ s cg hρ hs ζ dat.nonconstant dat.family J
        (fun i => (if mb i = 0 then SourcedBBFChild.bulk U else .sourced (mb i) (fun j => (eb i j : Q[Γ])) v)
          |>.kernel τ (κ + c) s (dat.degree i) (dat.color i) (dat.length i))) -
      periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V F m (fun i => (d i).val) b‖ ≤
    ((wR + wS) * ((∏ _ ∈ pins, P) * ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, Λ)) *
      (jetKernelOneStepCountedBranching (fun i => (d i).val + 2) A B 1 *
        ∏ i, ∑ a, sourcedMixedPlanarColorMass (eb i) V F (κ + c) ρ s (d i).val a) at h
  simp only [eb, mb, hc, hmass] at h
  unfold sourcedBBFReservedColorChartSum
  refine h.trans_eq ?_
  change ((wR + wS) * ((∏ _ ∈ pins, P) * ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, Λ)) *
    (jetKernelOneStepCountedBranching (fun i => (d i).val + 2) A B 1 *
      ∏ i, if b i then M (d i).val else M₀ (d i).val) = _
  have hPartition :
      ((∏ _ ∈ pins, P) * ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, Λ) *
          (∏ i, if b i then M (d i).val else M₀ (d i).val) =
        (if b root then M (d root).val else M₀ (d root).val) *
          ∏ j : {i : Fin (r + 1) // i ≠ root},
            (if mb j.val ≠ 0 then P else Λ) * (if b j.val then M (d j.val).val else M₀ (d j.val).val) :=
    mixedPinned_prod_partition root (fun j => mb j ≠ 0)
      (fun i => if b i then M (d i).val else M₀ (d i).val) P Λ pins (fun i => by simp [pins])
  rw [show ∀ l x y z : ℝ, l * x * (y * z) = l * y * (x * z) by intros; ring, hPartition]
  have hline (j : {i : Fin (r + 1) // i ≠ root}) :
      (if mb j.val ≠ 0 then P else Λ) * (if b j.val then M (d j.val).val else M₀ (d j.val).val) =
        if b j.val then P * M (d j.val).val else Λ * M₀ (d j.val).val := by
    cases hi : b j.val <;> simp [mb, hi, hm.ne']
  simp only [hroot, ite_true, hline, mul_assoc]

end TiltedIsing.Impl.RG

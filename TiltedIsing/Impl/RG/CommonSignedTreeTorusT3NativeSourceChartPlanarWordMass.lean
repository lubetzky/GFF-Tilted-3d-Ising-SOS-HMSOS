-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteRaw
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarDecode
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarFibreMass

/-! # Absolute planar colour mass at a fixed retained word -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem rawSector_cast {N M : ℕ} (h : N = M)
    (F : (Fin N → JetLeg) → (Fin N → ℤ × ℤ) → ℂ)
    (α : Fin M → JetLeg) (x : Fin M → ℤ × ℤ) :
    sourceRGRawSector F M α x = sourceRGRawSector F N (α ∘ Fin.cast h) (x ∘ Fin.cast h) := by
  subst M
  rfl

private theorem summable_tsum_le_of_equiv {X Y : Type*} (L : X ≃ Y)
    (f : X → ℝ) (g : Y → ℝ) (h : ∀ v, f v = g (L v)) {B : ℝ}
    (hg : Summable g ∧ (∑' v, g v) ≤ B) :
    Summable f ∧ (∑' v, f v) ≤ B := by
  rw [show f = g ∘ L from funext h]
  exact ⟨L.summable_iff.mpr hg.1, L.tsum_eq g ▸ hg.2⟩

/-- A nonempty allocation of a single source support provides the pinned
complete-word convergence used by both the raw and chart readouts. -/
theorem JetKernelOneStepColorDatum.planarAllocation_fibres_summable_of_pinned_norm
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (a : Fin (r + 1) → Bool) (root : Fin (r + 1)) (ha : a root = true)
    : let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    let M := fun i => if a i then m else 0
    let B := fun i => if M i = 0 then V.value else S
    let K i := d.liftedSourcedInput (fun f => B i (f + 2)) χ ρ s i
    ∀ w, Summable (fun v : SourcedWordFiber Γ w =>
      ‖finiteVolumeBBFLiftedWordBulk d.family K G v.val‖) := by
  classical
  intro s τ χ G hV hS hPoint M B K
  let pins (i : Fin (r + 1)) : Fin (M i) → ℤ × ℤ :=
    fun j => e ⟨j.val, j.isLt.trans_le (by dsimp [M]; split <;> omega)⟩
  have hpins : Set.range e ⊆ ⋃ i, Set.range (pins i) := by
    rintro _ ⟨j, rfl⟩
    refine Set.mem_iUnion.mpr ⟨root, ⟨⟨j.val, ?_⟩, rfl⟩⟩
    simpa [M, ha] using j.isLt
  have hp (i : Fin (r + 1)) (hi : M i ≠ 0) :
      planarSourcedJetRowNorm (pins i) (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ := by
    have hai : a i = true := by
      cases he : a i
      · exact (hi (by simp [M, he])).elim
      · rfl
    have hMi : M i = m := by simp [M, hai]
    have heq : pins i = e ∘ Fin.cast hMi := rfl
    rw [heq]
    have hCast (l : ℕ) (hl : l = m) :
        planarSourcedJetRowNorm (e ∘ Fin.cast hl) (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ := by
      subst l
      simpa using hS
    exact hCast (M i) hMi
  have hF := d.periodizedMixed_fibre_summable_of_pinned_norm Γ D k g θ hθ κ c ρ cg
    c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg (fun _ => V) M pins
    (fun _ f => S (f + 2)) root (by simpa [M, ha] using hm)
    (fun i => ⟨0, by rw [d.length]; omega⟩) e hpins (fun _ => hV) hp hPoint
  rw [d.mixedInput_eq_rawLift τ ρ s (fun _ => V) (fun _ => S) M] at hF
  exact hF

/-- The absolute lift sum at a fixed retained word is dominated by the
absolute colour chart with a multiplier independent of the incoming degrees.
The nonempty allocation supplies a source pin (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem JetKernelOneStepColorDatum.planarWordMass_le_of_pinned_norm
    {r n m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (a : Fin (r + 1) → Bool) (root : Fin (r + 1)) (ha : a root = true)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun f => S (f + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    let M := fun i => if a i then m else 0
    let W (π : Equiv.Perm (Fin (n + 2))) :=
      ‖(sourcedJetChartWeight Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2)
        ⟨n, α ∘ π, x ∘ π⟩ : ℂ)‖⁻¹
    let f (v : Transfer.HmsosSampledShellPositionLifts Γ x) :=
      ‖(((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        ((∏ j, χ (α j) (v.val j)) *
          sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
            (fun i => if a i then S else V.value) (n + 2) α v.val)‖
    Summable f ∧ (∑' v, f v) ≤ ((n + 2).factorial : ℝ)⁻¹ * (∑ π, W π) *
      ‖d.absoluteLiftMixedChart Γ e D k g θ κ ρ cg hρ ζ (fun _ => V)
        (fun _ f => S (f + 2)) M‖ := by
  classical
  intro s τ χ G hV hS hPoint M W f
  by_cases hn : d.external = n + 2
  · have hF := d.planarAllocation_fibres_summable_of_pinned_norm Γ e hm D k g θ hθ
      κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg V S a root ha hV hS hPoint
    have h := d.absoluteLiftMixedChart_raw_mass_le_of_fibres hn Γ e D k g θ κ ρ cg
      hρ hcg ζ (fun _ => V) (fun _ => S) M α x hF
    let E := finCongr hn
    let L : Transfer.HmsosSampledShellPositionLifts Γ x ≃
        Transfer.HmsosSampledShellPositionLifts Γ (x ∘ Fin.cast hn) :=
      { toFun := fun v => ⟨v.val ∘ E, fun j => v.property (E j)⟩
        invFun := fun v => ⟨v.val ∘ E.symm, fun j => by
          simpa [E] using v.property (E.symm j)⟩
        left_inv := fun v => Subtype.ext (funext fun j => by simp [Function.comp_apply])
        right_inv := fun v => Subtype.ext (funext fun j => by simp [Function.comp_apply]) }
    have hB : (fun i => if M i = 0 then V.value else S) =
        fun i => if a i then S else V.value := by
      funext i
      cases hi : a i <;> simp [M, hi, hm.ne']
    have hraw (v : Transfer.HmsosSampledShellPositionLifts Γ x) :
        sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
          (fun i => if a i then S else V.value) (n + 2) α v.val =
        sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
          (fun i => if a i then S else V.value) d.external (α ∘ Fin.cast hn) (L v).val := by
      exact rawSector_cast hn _ α v.val
    dsimp only at h
    rw [hB] at h
    have hPhase (v : Transfer.HmsosSampledShellPositionLifts Γ x) :
        (∏ j, χ (α j) (v.val j)) = ∏ j, χ ((α ∘ Fin.cast hn) j) ((L v).val j) :=
      (Fintype.prod_equiv E (fun j => χ (α (E j)) (v.val (E j)))
        (fun j => χ (α j) (v.val j)) (fun _ => rfl)).symm
    have hW :
        (∑ π : Equiv.Perm (Fin d.external),
          ‖(sourcedJetChartWeight Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2)
            ⟨n, ((α ∘ Fin.cast hn) ∘ π) ∘ Fin.cast hn.symm,
              ((x ∘ Fin.cast hn) ∘ π) ∘ Fin.cast hn.symm⟩ : ℂ)‖⁻¹) = ∑ π, W π := by
      apply Fintype.sum_equiv (E.permCongr)
      intro π
      rfl
    let f' (v : Transfer.HmsosSampledShellPositionLifts Γ (x ∘ Fin.cast hn)) :=
      ‖(((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        ((∏ j, χ ((α ∘ Fin.cast hn) j) (v.val j)) *
          sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
            (fun i => if a i then S else V.value) d.external (α ∘ Fin.cast hn) v.val)‖
    have hEq (v : Transfer.HmsosSampledShellPositionLifts Γ x) : f v = f' (L v) := by
      dsimp only [f, f']
      rw [hPhase v, hraw v]
    apply summable_tsum_le_of_equiv L f f' hEq
    change Summable f' ∧ (∑' v, f' v) ≤
      (d.external.factorial : ℝ)⁻¹ *
        (∑ π : Equiv.Perm (Fin d.external),
          ‖(sourcedJetChartWeight Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2)
            ⟨n, ((α ∘ Fin.cast hn) ∘ π) ∘ Fin.cast hn.symm,
              ((x ∘ Fin.cast hn) ∘ π) ∘ Fin.cast hn.symm⟩ : ℂ)‖⁻¹) *
        ‖d.absoluteLiftMixedChart Γ e D k g θ κ ρ cg hρ ζ (fun _ => V)
          (fun _ f => S (f + 2)) M‖ at h
    rw [hW, congrArg Nat.factorial hn] at h
    exact h
  · have hf : f = 0 := by
      funext v
      have hz : sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
          (fun i => if a i then S else V.value) (n + 2) α v.val = 0 := by
        change (if h : n + 2 = d.external then _ else 0) = 0
        exact dite_eq_right (Ne.symm hn)
      dsimp only [f, Pi.zero_apply]
      rw [hz, mul_zero, mul_zero, norm_zero]
    rw [hf]
    exact ⟨summable_zero, by simp only [Pi.zero_apply, tsum_zero]; positivity⟩

end TiltedIsing.Impl.RG

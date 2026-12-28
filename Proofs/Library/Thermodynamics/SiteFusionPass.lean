import XXZ.PhaseFourSiteFusionMove

/-! Zhou Appendix B. Move the matrix acting on the two auxiliary
spaces through the two passes. The two local parameters have the
same sum at every site. -/
noncomputable section
open Complex Function
namespace XXZ.Step61.Site.Fusion.Spin

variable {I : Type} [DecidableEq I] {M : ℕ} {η : ℂ} {f g z : Space I}

def Eqv (M : ℕ) (f g : Space I) := ∀ b l, l ≤ M → ∀ x, f b l x = g b l x

omit [DecidableEq I] in
theorem Eqv.refl (M : ℕ) (f : Space I) : Eqv M f f := fun _ _ _ _ => rfl

omit [DecidableEq I] in
theorem Eqv.trans (h : Eqv M f g) (h' : Eqv M g z) : Eqv M f z :=
  fun b l hl x => (h b l hl x).trans (h' b l hl x)

omit [DecidableEq I] in
theorem Eqv.symm (h : Eqv M f g) : Eqv M g f := fun b l hl x => (h b l hl x).symm

theorem Eqv.old (h : Eqv M f g) (η v : ℂ) (i : I) :
    Eqv M (old M η v i f) (old M η v i g) := by
  intro b l hl x
  have hh := pass_congr M η (fun _ : I => v) [i] (f b) (g b) (h b)
  exact hh l hl x

theorem Eqv.fresh (h : Eqv M f g) (η w : ℂ) (i : I) :
    Eqv M (fresh η w i f) (fresh η w i g) := by
  intro b l hl x
  simp only [Spin.fresh,h _ l hl]

omit [DecidableEq I] in
theorem Eqv.bridge (h : Eqv M f g) (η v : ℂ) :
    Eqv M (bridge M η v f) (bridge M η v g) := by
  intro b l hl x
  simp only [Spin.bridge,h _ l hl,h _ (l-1) (by omega)]
  rcases hl.eq_or_lt with e|e
  · simp [e,p_zero]
  rw [h _ _ e]

theorem disjoint (η v w : ℂ) {i j : I} (e : i ≠ j) (f : Space I) :
    old M η v i (fresh η w j f) = fresh η w j (old M η v i f) := by
  funext b l x
  have hu (a b : Bool) : update (update x j a) i b = update (update x i b) j a :=
    update_comm e.symm _ _ _
  simp only [fresh,old_eq,update_of_ne e,update_of_ne e.symm,hu]
  split_ifs <;> ring

def oldPass (M : ℕ) (η : ℂ) (v : I → ℂ) (a : List I) (f : Space I) : Space I :=
  fun b => pass M η v a (f b)

def freshPass (η : ℂ) (w : I → ℂ) : List I → Space I → Space I
  | [], f => f
  | i::a, f => fresh η (w i) i (freshPass η w a f)

theorem cons_old (η : ℂ) (v : I → ℂ) (i : I) (a : List I) (f : Space I) :
    oldPass M η v (i::a) f = old M η (v i) i (oldPass M η v a f) := rfl

theorem reverse_old (η : ℂ) (v : I → ℂ) (i : I) (a : List I) (f : Space I) :
    oldPass M η v (i::a).reverse f = oldPass M η v a.reverse (old M η (v i) i f) := by
  funext b
  rw [oldPass,List.reverse_cons,pass_append]
  rfl

theorem Eqv.pass (h : Eqv M f g) (η : ℂ) (v : I → ℂ) (a : List I) :
    Eqv M (oldPass M η v a f) (oldPass M η v a g) := by
  intro b l hl x
  exact pass_congr M η v a _ _ (h b) l hl x

theorem fresh_oldPass (M : ℕ) (η w : ℂ) (v : I → ℂ) (a : List I) {j : I}
    (h : j ∉ a) (f : Space I) :
    fresh η w j (oldPass M η v a f) = oldPass M η v a (fresh η w j f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [cons_old,cons_old,←disjoint (i:=i) (j:=j) η _ _ (by intro e; apply h; simp [e]),
      ih (fun hh => h (List.mem_cons_of_mem _ hh))]

theorem old_freshPass (M : ℕ) (η v : ℂ) (w : I → ℂ) (a : List I) {j : I}
    (h : j ∉ a) (f : Space I) :
    old M η v j (freshPass η w a f) = freshPass η w a (old M η v j f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [freshPass,freshPass,disjoint (i:=j) (j:=i) η _ _ (by intro e; apply h; simp [e]),
      ih (fun hh => h (List.mem_cons_of_mem _ hh))]

theorem move_all (M : ℕ) (η d : ℂ) (v w : I → ℂ) (h : ∀ i, v i + w i = d)
    (a : List I) (ha : a.Nodup) (f : Space I) :
    Eqv M (oldPass M η v a.reverse (bridge M η d (freshPass η w a f)))
      (freshPass η w a (bridge M η d (oldPass M η v a.reverse f))) := by
  induction a generalizing f with
  | nil => exact Eqv.refl _ _
  | cons i a ih =>
    obtain ⟨hi,ha⟩ := List.nodup_cons.mp ha
    rw [reverse_old,reverse_old,freshPass,freshPass]
    have hd : Eqv M (old M η (v i) i (bridge M η d (fresh η (w i) i (freshPass η w a f))))
        (fresh η (w i) i (bridge M η d (old M η (v i) i (freshPass η w a f)))) := by
      rw [←h i]
      exact fun b l hl x => move _ _ _ _ _ hl b x
    apply (hd.pass η v a.reverse).trans
    rw [←fresh_oldPass M η (w i) v a.reverse (j:=i) (by simpa using hi),old_freshPass _ _ _ _ _ hi]
    exact (ih ha _).fresh _ _ _

end XXZ.Step61.Site.Fusion.Spin
end

/-! Two equivalent orderings of the double row, before and after
the Yang–Baxter moves. -/
noncomputable section
open Complex Function
namespace XXZ.Step61.Site.Fusion.Spin

variable {I : Type} [DecidableEq I] {M : ℕ} {η : ℂ} {f g z : Space I}

def jointPass (M : ℕ) (η : ℂ) (v : I → ℂ) : List I → Space I → Space I
  | [], f => f
  | i::a, f => joint M η (v i) i (jointPass M η v a f)

theorem old_new (M : ℕ) (η : ℂ) (v w : I → ℂ) (hw : ∀ i, w i = v i + M*η)
    (a : List I) (ha : a.Nodup) (f : Space I) :
    jointPass M η v a f = oldPass M η v a (freshPass η w a f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    obtain ⟨hi,ha⟩ := List.nodup_cons.mp ha
    rw [jointPass,joint,ih ha,freshPass,cons_old,hw i,fresh_oldPass _ _ _ _ _ hi]

omit [DecidableEq I] in
theorem Eqv.right (h : Eqv M f g) (η u : ℂ) : Eqv M (atRight M η u f) (atRight M η u g) := by
  intro b l hl x
  simp only [atRight,h _ l hl,h _ (l-1) (by omega)]
  rcases hl.eq_or_lt with e|e
  · simp [e,p_zero]
  rw [h _ _ e]

def applyDiag (d : ℕ → ℂ) (f : Space I) : Space I := fun b => diagAux d (f b)

omit [DecidableEq I] in
theorem Eqv.diag (h : Eqv M f g) (d : ℕ → ℂ) : Eqv M (applyDiag d f) (applyDiag d g) :=
  fun b l hl x => congrArg (d l * ·) (h b l hl x)

theorem slide (d : ℕ → ℂ) (η : ℂ) (w : I → ℂ) (a : List I) (f : Space I) :
    freshPass η w a (applyDiag d f) = applyDiag d (freshPass η w a f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [freshPass,ih,freshPass]
    funext b l x
    simp only [applyDiag,diagAux,fresh]
    split <;> ring

def row (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (f : Aux I) :=
  pass M η (fun i => u-θ i) a
    (diagAux (leftD (cshift η u) M) (pass M η (fun i => u+θ i) a.reverse f))

def oldRow (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (f : Space I) : Space I :=
  fun b => row M η u θ a (f b)

def newRow (η w : ℂ) (θ : I → ℂ) (a : List I) (f : Space I) :=
  freshPass η (fun i => w-θ i) a (freshPass η (fun i => w+θ i) a.reverse f)

def double (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (f : Space I) :=
  atRight M η u
    (jointPass M η (fun i => u-θ i) a
      (atLeft M η u (jointPass M η (fun i => u+θ i) a.reverse f)))

def product (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (f : Space I) :=
  atRight M η u
    (oldRow M η u θ a
      (bridge M η (2*u+M*η) (newRow η (shift η u M) θ a f)))

theorem reorder (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (ha : a.Nodup)
    (f : Space I) :
    Eqv M (double M η u θ a f) (product M η u θ a f) := by
  let v := fun i => u - θ i
  let v' := fun i => u + θ i
  let w := fun i => shift η u M - θ i
  let w' := fun i => shift η u M + θ i
  have h1 (i) : w i = v i + M*η := by unfold w v shift; ring
  have h2 (i) : w' i = v' i + M*η := by unfold w' v' shift; ring
  have h3 (i) : v' i + w i = 2*u+M*η := by unfold w v' shift; ring
  let d := leftD (cshift η u) M
  have he : atLeft M η u (I:=I) = fun z => applyDiag d (bridge M η (2*u+M*η) z) := rfl
  rw [double,old_new M η v w h1 _ ha,old_new M η v' w' h2 a.reverse (by simpa using ha),he,slide]
  have hm := move_all M η (2*u+M*η) v' w h3 a ha (freshPass η w' a.reverse f)
  exact ((hm.symm.diag d).pass η v a).right η u

end XXZ.Step61.Site.Fusion.Spin
end

/-! Linearity of the ordered products and the trace over the old
auxiliary spin. The variables outside the physical auxiliary range
are ignored. -/
noncomputable section
open Complex Function
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe

variable {I : Type} [DecidableEq I] {M : ℕ} {η : ℂ}

theorem gate_smul (M : ℕ) (η v : ℂ) (i : I) (c : ℂ) (f : Aux I) :
    gate M η v i (c • f) = c • gate M η v i f := by
  funext l x
  simp only [gate,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem gate_add (M : ℕ) (η v : ℂ) (i : I) (f g : Aux I) :
    gate M η v i (f+g) = gate M η v i f + gate M η v i g := by
  funext l x
  simp only [gate,Pi.add_apply]
  split_ifs <;> ring

theorem pass_smul (M : ℕ) (η : ℂ) (v : I → ℂ) (a : List I) (c : ℂ) (f : Aux I) :
    pass M η v a (c • f) = c • pass M η v a f := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [pass,ih,gate_smul,pass]

theorem pass_add (M : ℕ) (η : ℂ) (v : I → ℂ) (a : List I) (f g : Aux I) :
    pass M η v a (f+g) = pass M η v a f + pass M η v a g := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [pass,ih,gate_add,pass,pass]

omit [DecidableEq I] in
theorem diag_smul (d : ℕ → ℂ) (c : ℂ) (f : Aux I) :
    diagAux d (c • f) = c • diagAux d f := by
  funext l x
  simp only [diagAux,Pi.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq I] in
theorem diag_add (d : ℕ → ℂ) (f g : Aux I) : diagAux d (f+g) = diagAux d f + diagAux d g := by
  funext l x
  exact mul_add _ _ _

def rowMap (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) : Module.End ℂ (Aux I) where
  toFun := row M η u θ a
  map_add' := by intro f g; rw [row,pass_add,diag_add,pass_add]; rfl
  map_smul' := by intro c f; rw [row,pass_smul,diag_smul,pass_smul]; rfl

theorem row_agree (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (f g : Aux I)
    (h : ∀ l ≤ M, ∀ x, f l x = g l x) :
    ∀ l ≤ M, ∀ x, row M η u θ a f l x = row M η u θ a g l x := by
  apply pass_congr
  intro l hl x
  exact congrArg (_ * ·) (pass_congr M η _ a.reverse f g h l hl x)

theorem oldPass_add (M : ℕ) (η : ℂ) (v : I → ℂ) (a : List I) (f g : Space I) :
    oldPass M η v a (f+g) = oldPass M η v a f + oldPass M η v a g := by
  funext b
  exact pass_add _ _ _ _ _ _

theorem freshPass_add (η : ℂ) (w : I → ℂ) (a : List I) (f g : Space I) :
    freshPass η w a (f+g) = freshPass η w a f + freshPass η w a g := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [freshPass,ih,freshPass,freshPass]
    funext b l x
    simp only [fresh,Pi.add_apply]
    split <;> ring

omit [DecidableEq I] in
theorem bridge_add (M : ℕ) (η v : ℂ) (f g : Space I) :
    bridge M η v (f+g) = bridge M η v f + bridge M η v g := by
  funext b l x
  simp only [bridge,Pi.add_apply]
  split <;> ring

omit [DecidableEq I] in
theorem right_add (M : ℕ) (η u : ℂ) (f g : Space I) :
    atRight M η u (f+g) = atRight M η u f + atRight M η u g := by
  funext b l x
  simp only [atRight,Pi.add_apply]
  split <;> ring

theorem product_add (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (f g : Space I) :
    product M η u θ a (f+g) = product M η u θ a f + product M η u θ a g := by
  have h (f g : Space I) : oldRow M η u θ a (f+g) =
      oldRow M η u θ a f + oldRow M η u θ a g := by
    funext b
    exact (rowMap _ _ _ _ _).map_add (f b) (g b)
  simp only [product,newRow,freshPass_add,bridge_add,h,right_add]

def slot (k : ℕ) (w : SpinAmplitudes I) : Aux I := fun l x => if l=k then w x else 0

def slotMap (k : ℕ) : SpinAmplitudes I →ₗ[ℂ] Aux I where
  toFun := slot k
  map_add' := by
    intro v w
    funext l x
    by_cases h : l=k <;> simp [slot,h]
  map_smul' := by
    intro c w
    funext l x
    by_cases h : l=k <;> simp [slot,h]

def basis (b : Bool) (k : ℕ) (w : SpinAmplitudes I) : Space I :=
  fun a => if a=b then slot k w else 0

def traced (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (w : SpinAmplitudes I) :
    SpinAmplitudes I := fun x => ∑ k ∈ Finset.range (M+1),
      rightD (cshift η u) M k * row M η u θ a (slot k w) k x

def traceMap (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) : Module.End ℂ (SpinAmplitudes I) where
  toFun := traced M η u θ a
  map_add' := by
    intro v w
    have h (k) : slot k (v+w) = slot k v + slot k w := (slotMap k).map_add v w
    have g (f g) : row M η u θ a (f+g) = row M η u θ a f + row M η u θ a g :=
      (rowMap M η u θ a).map_add f g
    funext x
    simp only [traced,h,g,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c w
    have h (k) : slot k (c • w) = c • slot k w := (slotMap k).map_smul c w
    have g (f) : row M η u θ a (c • f) = c • row M η u θ a f :=
      (rowMap M η u θ a).map_smul c f
    funext x
    simp only [traced,h,g,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end XXZ.Step61.Site.Fusion.Spin
end


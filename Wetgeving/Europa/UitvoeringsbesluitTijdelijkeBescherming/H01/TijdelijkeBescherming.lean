import Basis.Verwijzing
import Basis.Kalender

/-!
# Uitvoeringsbesluit (EU) 2022/382: tijdelijke bescherming voor ontheemden uit Oekraïne

Bron: Nederlandse tekst van het Publicatiebureau van de EU, CELEX 32022D0382, met de verlengingen 32023D2409, 32024D1836, 32025D1460 en
32026D1912 en de rectificatie 32026D1912R(01).

Art. 2 zegt wie eronder valt. Hoe lang het geldt, staat in de verlengingen. Art. 2 van besluit 2026/1912 stelt een extra voorwaarde.
-/

namespace Wetgeving.UitvoeringsbesluitTijdelijkeBescherming

/-- Art. 2 lid 1: ontheemd "sinds 24 februari 2022", de dag waarop de invasie begon. -/
def invasie : Datum := ⟨2022, 2, 24⟩

/-- Art. 2 lid 4: de verwanten die tot een gezin kunnen horen. -/
@[artikel "2" 4]
inductive Verwant where
  | huwelijkspartner
  /-- a: een duurzame relatie; `gelijkbehandeld`: de lidstaat behandelt ongehuwde paren in het vreemdelingenrecht vergelijkbaar. -/
  | partner (gelijkbehandeld : Bool)
  /-- b: een kind van de persoon of van zijn huwelijkspartner. -/
  | kind (minderjarig ongehuwd : Bool)
  /-- c: een ander naast familielid. -/
  | ander (samenwonend afhankelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 2 lid 4: deel van het gezin, "voor zover het gezin vóór 24 februari 2022 reeds in Oekraïne een gezin was en in Oekraïne verbleef". -/
@[artikel "2" 4]
def art2_lid4_gezinslid (gezinBestondInOekraine : Bool) : Verwant → Bool
  | .huwelijkspartner => gezinBestondInOekraine
  | .partner g => gezinBestondInOekraine && g
  | .kind m o => gezinBestondInOekraine && m && o
  | .ander s a => gezinBestondInOekraine && s && a

/-- De feiten over een persoon, voor zover art. 2 ze gebruikt. -/
structure Persoon where
  /-- De dag waarop hij ontheemd raakte door de invasie; `none` als dat niet zo is. -/
  ontheemdOp : Option Dag
  oekraienser : Bool := false
  /-- Verbleef vóór 24 februari 2022 in Oekraïne. -/
  verbleef : Bool := false
  /-- Genoot vóór die dag in Oekraïne internationale of gelijkwaardige nationale bescherming. -/
  beschermdInOekraine : Bool := false
  /-- Verwant van iemand van lid 1 onder a of b; het tweede deel zegt of dat gezin al in Oekraïne bestond. -/
  verwantVanAofB : Option (Verwant × Bool) := none
  /-- Verbleef vóór die dag legaal in Oekraïne, niet als Oekraïner. -/
  legaalVerblijf : Bool := false
  /-- Dat verblijf berustte op een geldige permanente verblijfsvergunning. -/
  permanenteVergunning : Bool := false
  /-- Kan in veilige en duurzame omstandigheden terug naar zijn land of regio van oorsprong. -/
  kanVeiligTerug : Bool := false
  /-- Komt zijn militaire verplichtingen in Oekraïne na, met bewijs waar dat nodig is, of heeft er geen. -/
  militaireVerplichtingenInOrde : Bool := true
  /-- De dag vanaf wanneer hij zonder onderbreking tijdelijke bescherming geniet in deze lidstaat. -/
  beschermdSinds : Option Dag := none
  deriving DecidableEq, Repr

/-- Ontheemd geraakt op of na 24 februari 2022. -/
@[artikel "2" 1]
def Persoon.ontheemd (p : Persoon) : Bool := p.ontheemdOp.any fun d => decide (invasie.nr ≤ d)

/-- Art. 2 lid 1: op deze mensen is het besluit altijd van toepassing. -/
@[artikel "2" 1]
def art2_lid1 (p : Persoon) : Bool :=
  p.ontheemd && ((p.oekraienser && p.verbleef) || (!p.oekraienser && p.beschermdInOekraine) ||
    p.verwantVanAofB.any fun (v, g) => art2_lid4_gezinslid g v)

/-- Wat een lidstaat kiest voor de mensen die niet onder lid 1 vallen. -/
structure Lidstaatkeuze where
  /-- Lid 2: past dit besluit toe, en niet "passende bescherming uit hoofde van hun eigen nationale recht". -/
  lid2_ditBesluit : Bool
  /-- Lid 3: past het besluit ook toe op anderen die legaal in Oekraïne verbleven. -/
  lid3_ookAnderen : Bool
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: wie een permanente vergunning had en niet veilig terug kan, krijgt bescherming; de lidstaat kiest volgens welk recht. -/
@[artikel "2" 2]
def art2_lid2 (p : Persoon) : Bool :=
  p.ontheemd && !p.oekraienser && p.legaalVerblijf && p.permanenteVergunning && !p.kanVeiligTerug

/-- Art. 2 lid 3: op andere mensen die legaal in Oekraïne verbleven en niet veilig terug kunnen, mág een lidstaat het besluit toepassen. -/
@[artikel "2" 3]
def art2_lid3 (p : Persoon) : Bool := p.ontheemd && !p.oekraienser && p.legaalVerblijf && !p.kanVeiligTerug

/-- Art. 2: de persoon hoort tot een categorie waarop deze lidstaat het besluit toepast. -/
@[artikel "2"]
def art2_categorie (k : Lidstaatkeuze) (p : Persoon) : Bool :=
  art2_lid1 p || (k.lid2_ditBesluit && art2_lid2 p) || (k.lid3_ookAnderen && art2_lid3 p)

/-- Art. 4: in werking op de dag van bekendmaking. -/
@[artikel "4"]
def eersteDag : Datum := ⟨2022, 3, 4⟩

/-- Tot en met welke dag de bescherming telkens duurde: het eerste jaar, de automatische verlenging (art. 4 lid 1 van Richtlijn 2001/55/EG) en de
besluiten 2023/2409, 2024/1836, 2025/1460 en 2026/1912. -/
def laatsteDagen : List Datum :=
  [⟨2023, 3, 4⟩, ⟨2024, 3, 4⟩, ⟨2025, 3, 4⟩, ⟨2026, 3, 4⟩, ⟨2027, 3, 4⟩, ⟨2028, 3, 4⟩]

/-- De laatste dag van de tijdelijke bescherming, met alle verlengingen die nu bekend zijn. -/
def laatsteDag : Datum := ⟨2028, 3, 4⟩

/-- De tijdelijke bescherming geldt op deze dag. -/
def geldtOp (d : Dag) : Bool := decide (eersteDag.nr ≤ d) && decide (d ≤ laatsteDag.nr)

/-- Besluit 2026/1912, art. 2 en 3, zoals gerectificeerd: de laatste dag waarop iemand beschermd moest zijn om buiten de militaire voorwaarde
te blijven. In het eerste Publicatieblad stond 30 juli 2026. -/
def besluit2026_1912_peildag : Datum := ⟨2026, 8, 4⟩

/-- Besluit 2026/1912, art. 2: vanaf de dag na de peildag krijgt alleen bescherming wie zijn militaire verplichtingen in Oekraïne nakomt.
Wie op de peildag al beschermd was en dat zonder onderbreking bleef, houdt haar. -/
def besluit2026_1912_art2 (peildag : Datum) (p : Persoon) (d : Dag) : Bool :=
  decide (d ≤ peildag.nr) || p.militaireVerplichtingenInOrde || p.beschermdSinds.any fun s => decide (s ≤ peildag.nr)

/-- De persoon valt op deze dag onder het besluit "of een verlenging daarvan". -/
@[artikel "2"]
def valtOnder (k : Lidstaatkeuze) (p : Persoon) (d : Dag) : Bool :=
  geldtOp d && art2_categorie k p && besluit2026_1912_art2 besluit2026_1912_peildag p d

/-- **Elke verlenging duurt precies een jaar**, en de laatste bepaalt het einde. -/
theorem verlengingen_eenJaar :
    laatsteDagen.head? = some (eersteDag.plusJaren 1) ∧ laatsteDagen.getLast? = some laatsteDag ∧
    laatsteDagen.tail = laatsteDagen.dropLast.map (·.plusJaren 1) := by decide

/-- De bescherming begint op 4 maart 2022 en eindigt na 4 maart 2028, niet een dag eerder of later. -/
theorem geldtOp_grenzen :
    geldtOp (Datum.nr ⟨2022, 3, 3⟩) = false ∧ geldtOp (Datum.nr ⟨2022, 3, 4⟩) = true ∧
    geldtOp (Datum.nr ⟨2028, 3, 4⟩) = true ∧ geldtOp (Datum.nr ⟨2028, 3, 5⟩) = false := by decide

/-- **Wie vóór de invasie vertrok, valt er niet onder**, ook niet via lid 2 of 3. -/
theorem voorInvasie_buiten (k : Lidstaatkeuze) (p : Persoon) (d : Dag) (h : ∀ x, p.ontheemdOp = some x → x < invasie.nr) :
    valtOnder k p d = false := by
  have ho : p.ontheemd = false := by
    unfold Persoon.ontheemd
    cases hx : p.ontheemdOp with
    | none => rfl
    | some x => simpa using h x hx
  simp [valtOnder, art2_categorie, art2_lid1, art2_lid2, art2_lid3, ho]

/-- Een Oekraïner die op de dag van de invasie vluchtte valt eronder; wie een dag eerder vertrok niet. -/
theorem invasiedag_teltMee (k : Lidstaatkeuze) :
    valtOnder k { ontheemdOp := some (Datum.nr ⟨2022, 2, 24⟩), oekraienser := true, verbleef := true } eersteDag.nr = true ∧
    valtOnder k { ontheemdOp := some (Datum.nr ⟨2022, 2, 23⟩), oekraienser := true, verbleef := true } eersteDag.nr = false := by
  obtain ⟨a, b⟩ := k; cases a <;> cases b <;> decide

/-- **Een Oekraïner die niet in Oekraïne woonde, heeft een beschermd gezinslid nodig.** Lid 2 en 3 gaan alleen over mensen die geen Oekraïner
zijn, dus de keuze van de lidstaat helpt hem niet. -/
theorem oekraienserElders_alleenGezin (k : Lidstaatkeuze) (p : Persoon) (ho : p.oekraienser = true) (hv : p.verbleef = false)
    (hg : p.verwantVanAofB = none) : art2_categorie k p = false := by
  simp [art2_categorie, art2_lid1, art2_lid2, art2_lid3, ho, hv, hg]

/-- Voor wie onder lid 1 valt, maakt de keuze van de lidstaat niet uit. -/
theorem lid1_geenKeuze (k : Lidstaatkeuze) (p : Persoon) (h : art2_lid1 p = true) : art2_categorie k p = true := by
  simp [art2_categorie, h]

/-- **Lid 2 gaat over een deel van de groep van lid 3**: een permanente vergunning maakt van "kunnen toepassen" een plicht om te beschermen. Kiest
een lidstaat voor lid 3, dan heeft de keuze bij lid 2 geen gevolg meer. -/
theorem lid2_binnenLid3 (p : Persoon) (h : art2_lid2 p = true) :
    art2_lid3 p = true ∧ ∀ a, art2_categorie ⟨a, true⟩ p = true := by
  have h3 : art2_lid3 p = true := by simp_all [art2_lid2, art2_lid3]
  exact ⟨h3, fun a => by simp [art2_categorie, h3]⟩

/-- Een student met een tijdelijke vergunning voor Oekraïne valt er alleen onder als de lidstaat lid 3 toepast en hij niet veilig terug kan. -/
theorem student_alleenLid3 (a b veilig : Bool) :
    art2_categorie ⟨a, b⟩ { ontheemdOp := some invasie.nr, legaalVerblijf := true, kanVeiligTerug := veilig } = (b && !veilig) := by
  cases a <;> cases b <;> cases veilig <;> decide

/-- Wie in Oekraïne erkend vluchteling was, valt onder lid 1, met of zonder permanente vergunning. -/
theorem vluchtelingInOekraine_lid1 (p : Persoon) (h : p.ontheemd = true) (ho : p.oekraienser = false) (hb : p.beschermdInOekraine = true) :
    art2_lid1 p = true := by simp [art2_lid1, h, ho, hb]

/-- **Een kind valt alleen onder het gezin als het minderjarig én ongehuwd is**; een ander familielid moet samenwonend én afhankelijk zijn
geweest. Een gezin dat pas na de invasie ontstond, telt nooit mee. -/
theorem art2_lid4_grenzen (m o s a g : Bool) (v : Verwant) :
    art2_lid4_gezinslid true (.kind m o) = (m && o) ∧ art2_lid4_gezinslid true (.ander s a) = (s && a) ∧
    art2_lid4_gezinslid true (.partner g) = g ∧ art2_lid4_gezinslid true .huwelijkspartner = true ∧ art2_lid4_gezinslid false v = false := by
  refine ⟨by simp [art2_lid4_gezinslid], by simp [art2_lid4_gezinslid], by simp [art2_lid4_gezinslid], rfl, ?_⟩
  cases v <;> simp [art2_lid4_gezinslid]

/-- Een gezinslid hoeft zelf geen Oekraïner te zijn en er niet te hebben gewoond. -/
theorem gezinslid_eigenNationaliteitTeltNiet (k : Lidstaatkeuze) (p : Persoon) (v : Verwant) (h : p.ontheemd = true)
    (hv : p.verwantVanAofB = some (v, true)) (hg : art2_lid4_gezinslid true v = true) : art2_categorie k p = true := by
  apply lid1_geenKeuze; simp [art2_lid1, h, hv, hg]

/-- Een Oekraïense dienstplichtige die zijn verplichtingen niet nakomt. -/
def dienstplichtige (sinds : Option Dag) : Persoon :=
  { ontheemdOp := some (Datum.nr ⟨2022, 6, 1⟩), oekraienser := true, verbleef := true, militaireVerplichtingenInOrde := false, beschermdSinds := sinds }

/-- **Wie zijn militaire verplichtingen niet nakomt, krijgt sinds 5 augustus 2026 geen nieuwe bescherming, maar verliest een bestaande niet.** -/
theorem militair_alleenNieuw (k : Lidstaatkeuze) :
    valtOnder k (dienstplichtige none) (Datum.nr ⟨2026, 8, 4⟩) = true ∧ valtOnder k (dienstplichtige none) (Datum.nr ⟨2026, 8, 5⟩) = false ∧
    valtOnder k (dienstplichtige (some (Datum.nr ⟨2026, 8, 4⟩))) (Datum.nr ⟨2026, 8, 5⟩) = true ∧
    valtOnder k (dienstplichtige (some (Datum.nr ⟨2026, 8, 5⟩))) (Datum.nr ⟨2026, 8, 5⟩) = false := by
  obtain ⟨a, b⟩ := k; cases a <;> cases b <;> decide

/-- **De rectificatie maakt verschil** voor wie van 31 juli tot en met 4 augustus 2026 bescherming kreeg: volgens de eerste tekst verloor hij haar
weer, volgens de verbeterde niet. -/
theorem rectificatie_maaktVerschil :
    besluit2026_1912_art2 ⟨2026, 7, 30⟩ (dienstplichtige (some (Datum.nr ⟨2026, 8, 1⟩))) (Datum.nr ⟨2026, 9, 1⟩) = false ∧
    besluit2026_1912_art2 besluit2026_1912_peildag (dienstplichtige (some (Datum.nr ⟨2026, 8, 1⟩))) (Datum.nr ⟨2026, 9, 1⟩) = true := by decide

end Wetgeving.UitvoeringsbesluitTijdelijkeBescherming

import Wetgeving.Rijk.Gemeentewet.H05.Commissies
import Wetgeving.Rijk.Gemeentewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Vernietiging

/-!
# Gemeentewet, hoofdstuk XVII: schorsing en vernietiging (art. 268–281a)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>
-/

namespace Wetgeving.Gemeentewet

/-- Wat vernietigd kan worden (art. 268). -/
@[artikel "268" 1, artikel "268" 2]
inductive Beslissingssoort where
  | besluit
  /-- Een niet-schriftelijke beslissing; `opRechtsgevolg`: gericht op enig rechtsgevolg. -/
  | nietSchriftelijk (opRechtsgevolg : Bool)
  /-- Feitelijk handelen. -/
  | feitelijk
  deriving DecidableEq, Repr

/-- Art. 268 lid 1: komt deze beslissing van het gemeentebestuur voor vernietiging in aanmerking? -/
@[artikel "268" 1, artikel "268" 2]
def Beslissingssoort.vernietigbaar : Beslissingssoort → Bool
  | .besluit => true
  | .nietSchriftelijk r => r
  | .feitelijk => false

/-- Art. 268 lid 1: vernietiging bij koninklijk besluit, volgens de regels van de Awb. -/
@[artikel "268" 1, artikel "268" 2]
def art268_kanVernietigen (s : Beslissingssoort) (bijKoninklijkBesluit : Bool) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond)
    (dag : Dag) : Bool :=
  s.vernietigbaar && bijKoninklijkBesluit && Awb.art10_34_bevoegd false true && b.kan g dag

vereist AlgemeneWetBestuursrecht art "10:34" voor art268_kanVernietigen omdat "de bevoegdheid volgt uit de wet"
vereist AlgemeneWetBestuursrecht art "10:35" voor art268_kanVernietigen omdat "strijd met het recht of het algemeen belang"
vereist Grondwet art "132" lid 4 voor art268_kanVernietigen omdat "vernietiging bij koninklijk besluit, op dezelfde gronden"

/-- Niet de minister, gedeputeerde staten of de commissaris vernietigen, alleen de Kroon. Dat is anders bij een commissie, waar de raad het
zelf kan (art. 85). -/
theorem art268_alleenKroon (s : Beslissingssoort) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (dag : Dag) :
    art268_kanVernietigen s false b g dag = false := by simp [art268_kanVernietigen]

/-! ## Voordragen voor vernietiging (art. 273 en 273a) -/

/-- Wie een besluit voor vernietiging voordraagt (art. 273 en 273a). -/
@[artikel "273" 1, artikel "273a" 1]
inductive Voordrager where
  | burgemeester | gedeputeerdeStaten | commissaris
  deriving DecidableEq, Repr

/-- Art. 273 lid 1 en 273a lid 1: tegen besluiten van welk orgaan. De burgemeester kan elk besluit melden, ook dat van hemzelf: de tekst maakt
geen uitzondering. -/
@[artikel "273" 1, artikel "273a" 1]
def Voordrager.mag : Voordrager → Orgaan → Bool
  | .burgemeester, _ => true
  | .gedeputeerdeStaten, o => o != .burgemeester
  | .commissaris, o => o == .burgemeester

/-- Voor elk orgaan is er precies één provinciale voordrager. -/
theorem Voordrager.verdeling (o : Orgaan) : Voordrager.mag .gedeputeerdeStaten o ≠ Voordrager.mag .commissaris o := by cases o <;> decide

/-- Art. 273 lid 1 en 273a lid 1: de laatste dag voor de mededeling, na de kennisneming: twee of tien dagen. -/
@[artikel "273" 1, artikel "273a" 1]
def Voordrager.uiterlijk (v : Voordrager) (kennis : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag kennis (.dagen (if v == .burgemeester then 2 else 10))

vereist AlgemeneTermijnenwet art "1" voor Voordrager.uiterlijk omdat "een termijn die in het weekend eindigt, loopt door tot de volgende werkdag"

/-- Een burgemeester die op vrijdag 9 februari 2024 kennisneemt van een besluit, heeft tot en met maandag. De
waarborg van twee werkdagen (art. 2 Algemene termijnenwet) geldt pas bij termijnen van drie dagen of meer. -/
example : Voordrager.uiterlijk .burgemeester (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 2, 12⟩) := by decide +kernel

/-- Aan wie de mededeling wordt bekendgemaakt (art. 273 lid 1 en 273a lid 1). -/
@[artikel "273" 1, artikel "273a" 1]
inductive Kennisnemer where
  | minister | orgaanVanBesluit | uitvoerendOrgaan | geadresseerde
  deriving DecidableEq, Repr

@[inherit_doc Kennisnemer, artikel "273" 1, artikel "273a" 1]
def Voordrager.meldtAan : Voordrager → List Kennisnemer
  | .burgemeester => [.minister, .orgaanVanBesluit, .uitvoerendOrgaan]
  | .gedeputeerdeStaten | .commissaris => [.minister, .orgaanVanBesluit, .uitvoerendOrgaan, .geadresseerde]

/-- Doet de burgemeester de mededeling, dan hoeft de burger voor wie het besluit is dat niet te horen, al ligt de uitvoering stil. -/
theorem Voordrager.geadresseerde_verschil :
    Kennisnemer.geadresseerde ∉ Voordrager.meldtAan .burgemeester ∧ Kennisnemer.geadresseerde ∈ Voordrager.meldtAan .gedeputeerdeStaten := by
  decide

/-- Art. 273 lid 2: gedeputeerde staten zenden de stukken met hun advies binnen een week door. -/
@[artikel "273" 2]
def art273_lid2_uiterlijk (dagtekening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekening (.weken 1)

/-- Een gedane mededeling en wat erop volgde (art. 273 lid 3 en 273a lid 2). -/
@[artikel "273" 3, artikel "273a" 2]
structure Vernietigingsmededeling where
  dagtekening : Dag
  /-- De laatste dag van de vier weken; zie `vierWeken`. -/
  einde : Dag
  /-- De dag waarop de minister liet weten dat er geen reden is voor schorsing of vernietiging. -/
  geenRedenen : Option Dag := none
  /-- De dag van schorsing of vernietiging. -/
  geschorstOfVernietigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 273 lid 3 en 273a lid 2: vier weken na de dagtekening. -/
@[artikel "273" 3, artikel "273a" 2]
def vierWeken (dagtekening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekening (.weken 4)

/-- Hoe het met de uitvoering staat. -/
@[artikel "273" 3, artikel "273a" 2]
inductive Uitvoering where
  /-- "wordt niet of niet verder uitgevoerd". -/
  | staakt
  /-- "wordt het uitgevoerd". -/
  | gaatDoor
  /-- Er is geschorst of vernietigd: dan bepaalt het koninklijk besluit het. -/
  | volgensKoninklijkBesluit
  deriving DecidableEq, Repr

/-- Art. 273 lid 3 en 273a lid 2: de uitvoering op een dag na de mededeling. -/
@[artikel "273" 3, artikel "273a" 2]
def Vernietigingsmededeling.uitvoering (m : Vernietigingsmededeling) (dag : Dag) : Uitvoering :=
  if m.geschorstOfVernietigd.any (fun d => decide (d ≤ dag) && decide (d ≤ m.einde)) then .volgensKoninklijkBesluit
  else if m.geenRedenen.any (· ≤ dag) || decide (m.einde < dag) then .gaatDoor
  else .staakt

/-- Stilzitten van de minister helpt de gemeente: na vier weken wordt het besluit uitgevoerd. -/
theorem Vernietigingsmededeling.stilzitten (m : Vernietigingsmededeling) (dag : Dag) (h : m.geschorstOfVernietigd = none)
    (hd : m.einde < dag) : m.uitvoering dag = .gaatDoor := by simp [uitvoering, h, hd]

/-- De vier weken begrenzen alleen het stilleggen. Vernietigen kan daarna nog steeds: art. 268 kent geen termijn. -/
example :
    let m : Vernietigingsmededeling := { dagtekening := Datum.nr ⟨2024, 2, 9⟩, einde := Datum.nr ⟨2024, 3, 8⟩ }
    vierWeken m.dagtekening = some m.einde ∧ m.uitvoering m.einde = .staakt ∧ m.uitvoering (m.einde + 1) = .gaatDoor ∧
      art268_kanVernietigen .besluit true {} (.recht false) (m.einde + 100) = true := by decide +kernel

/-- De vooraankondiging van gedeputeerde staten of de commissaris (art. 273a lid 3). -/
@[artikel "273a" 3]
structure Vooraankondiging where
  mededeling : Dag
  /-- De bevoegdheid tot het besluit komt uit een andere wet dan de Gemeentewet. -/
  andereWet : Bool
  /-- De grond is strijd met het recht, niet het algemeen belang. -/
  strijdMetRecht : Bool
  /-- De dag waarop art. 273a lid 1 is toegepast. -/
  lid1Toegepast : Option Dag := none
  /-- De dag waarop is meegedeeld dat lid 1 niet wordt toegepast. -/
  zietAf : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 273a lid 3: ligt het besluit door de vooraankondiging stil? Hooguit tien dagen (`einde`: de laatste dag daarvan). Daarna geldt de
mededeling van lid 1 zelf. -/
@[artikel "273a" 3]
def Vooraankondiging.legtStil (v : Vooraankondiging) (einde dag : Dag) : Bool :=
  v.andereWet && v.strijdMetRecht && decide (v.mededeling ≤ dag) && decide (dag ≤ einde) && !v.zietAf.any (· ≤ dag) &&
    !v.lid1Toegepast.any (· ≤ dag)

/-- Bij besluiten op grond van de Gemeentewet zelf, zoals een noodverordening, is er geen vooraankondiging. -/
theorem Vooraankondiging.nietBijGemeentewet (v : Vooraankondiging) (e d : Dag) (h : v.andereWet = false) : v.legtStil e d = false := by
  simp [legtStil, h]

/-! ## Schorsing (art. 274–277) -/

/-- Een voordracht aan de Koning (art. 274 en 278). -/
@[artikel "274" 1, artikel "274" 2, artikel "278" 1]
structure Voordracht where
  door : List Minister
  /-- Art. 274 lid 2: overleg met de minister van BZK. -/
  overleg : Bool := false
  /-- Art. 274 lid 2: schorsing moet onverwijld plaatsvinden. -/
  onverwijld : Bool := false
  /-- Art. 274 lid 2: de voordracht motiveert waarom overleg uitbleef. -/
  uitblijvenGemotiveerd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 274: de voordracht tot schorsing. Interpretatiekeuze: is de minister van BZK zelf degene wie het aangaat (`bzkZelf`), dan is overleg
zinloos en niet nodig. -/
@[artikel "274" 1, artikel "274" 2]
def Voordracht.schorsingInOrde (v : Voordracht) (bzkZelf : Bool) : Bool :=
  v.door.contains .wieHetAangaat && (bzkZelf || v.overleg || (v.onverwijld && v.uitblijvenGemotiveerd))

/-- Art. 278 lid 1: de voordracht tot vernietiging komt van of mede van de minister van BZK. -/
@[artikel "278" 1]
def Voordracht.vernietigingInOrde (v : Voordracht) : Bool := v.door.contains .onzeMinister

/-- Een vakminister kan alleen laten schorsen, maar niet alleen laten vernietigen. -/
theorem Voordracht.vakministerAlleen :
    let v : Voordracht := { door := [.wieHetAangaat], overleg := true }
    v.schorsingInOrde false = true ∧ v.vernietigingInOrde = false := by decide

/-- Art. 278 lid 2: art. 17 lid 3 van de Wet op de Raad van State geldt niet bij de voordracht tot vernietiging. -/
@[artikel "278" 2]
def art278_lid2_geldtArt17Lid3 : Bool := false

vereist WetOpDeRaadVanState art "17" lid 3 voor art278_lid2_geldtArt17Lid3 omdat "door art. 278 lid 2 uitgezonderd"

/-- Art. 275 en 278a lid 1: voor welke tijd het koninklijk besluit een voorziening kan treffen. -/
@[artikel "275", artikel "278a" 1]
def voorzieningGeldt (s : Option Awb.Schorsing) (vernietigingWerkt nieuwBesluitWerkt : Option Dag) (dag : Dag) : Bool :=
  s.any (·.geldt dag) || (vernietigingWerkt.any (· ≤ dag) && !nieuwBesluitWerkt.any (· ≤ dag))

vereist AlgemeneWetBestuursrecht art "10:44" voor voorzieningGeldt omdat "de duur van de schorsing"

/-- Er valt geen gat na een vernietiging: de voorziening kan lopen tot het nieuwe besluit werkt. -/
theorem voorziening_sluitAan (v n dag : Dag) (h : v ≤ dag) (hn : ¬ n ≤ dag) : voorzieningGeldt none (some v) (some n) dag = true := by
  simp [voorzieningGeldt, h, hn]

/-- Art. 277: het gemeentebestuur geeft in het gemeenteblad kennis dat een geschorst besluit niet op tijd is vernietigd. Alleen bij een
bekendgemaakt besluit. -/
@[artikel "277"]
def art277_kennisgevingNodig (bekendgemaakt : Bool) (schorsing : Awb.Schorsing) (vernietigd : Bool) (dag : Dag) : Bool :=
  bekendgemaakt && !vernietigd && decide (schorsing.begin_ ≤ dag) && !schorsing.geldt dag

/-- Die kennisgeving is ook definitief nieuws: na het einde van de schorsing kan het besluit niet meer worden vernietigd (art. 10:40 Awb). -/
theorem art277_daarnaVeilig (b : Awb.TeVernietigen) (s : Awb.Schorsing) (g : Awb.Vernietigingsgrond) (dag : Dag) (hs : b.schorsing = some s)
    (h : art277_kennisgevingNodig true s false dag = true) : art268_kanVernietigen .besluit true b g dag = false := by
  have hv : b.schorsingVoorbij dag = true := by
    simp only [art277_kennisgevingNodig, Bool.true_and, Bool.not_false] at h
    simpa [Awb.TeVernietigen.schorsingVoorbij, hs] using h
  simp [art268_kanVernietigen, b.naSchorsingNooit g dag hv]

vereist AlgemeneWetBestuursrecht art "10:40" voor art277_kennisgevingNodig omdat "na afloop van de schorsing geen vernietiging meer"

/-- Art. 279: elk van deze koninklijke besluiten staat in de Staatscourant. -/
@[artikel "279"]
inductive Staatscourantbesluit where
  | schorsing | opheffing | verlenging | vernietiging
  deriving DecidableEq, Repr

/-- Art. 279 en 277: waar het nieuws staat. Het Rijk gebruikt de Staatscourant; de afloop van een schorsing zonder vernietiging (`none`) komt
in het gemeenteblad. -/
@[artikel "279", artikel "277"]
def publicatieblad : Option Staatscourantbesluit → String
  | some _ => "Staatscourant"
  | none => "gemeenteblad"

/-! ## Na de vernietiging (art. 278a en 281) -/

/-- Wat het koninklijk besluit over het vervolg bepaalt (art. 278a en 281). -/
@[artikel "278a", artikel "281"]
structure Vernietigingsgevolg where
  /-- Art. 278a lid 2: het koninklijk besluit treedt in de plaats van het vernietigde besluit. -/
  inDePlaats : Bool := false
  /-- Art. 278a lid 2: het gemeentebestuur heeft gelet op het koninklijk besluit nog beleidsvrijheid. -/
  beleidsvrijheid : Bool := true
  /-- Art. 278a lid 3: er wordt geen nieuw besluit genomen. -/
  geenNieuwBesluit : Bool := false
  /-- Art. 281 lid 2: de laatste dag voor het nieuwe besluit. -/
  termijn : Option Dag := none
  /-- De dag van het nieuwe besluit. -/
  nieuwBesluit : Option Dag := none
  /-- Art. 278a lid 4: er is een aanwijzing gegeven (`some true`: zij is opgevolgd). -/
  aanwijzing : Option Bool := none
  deriving DecidableEq, Repr

namespace Vernietigingsgevolg

/-- Art. 278a lid 2: zelf voorzien mag alleen als er niets meer te kiezen valt. -/
@[artikel "278a" 2]
def geldig (g : Vernietigingsgevolg) : Bool := !g.inDePlaats || !g.beleidsvrijheid

/-- Art. 281 lid 1: moet het gemeentebestuur opnieuw besluiten? -/
@[artikel "281" 1, artikel "278a" 3]
def moetOpnieuwBesluiten (g : Vernietigingsgevolg) : Bool := !g.inDePlaats && !g.geenNieuwBesluit

/-- Zolang er beleidsvrijheid is, kan de Kroon de gemeente het nieuwe besluit niet uit handen nemen; hooguit bepaalt zij dat er geen komt. -/
theorem vrijheidBlijft (g : Vernietigingsgevolg) (hg : g.geldig = true) (hv : g.beleidsvrijheid = true) (hn : g.geenNieuwBesluit = false) :
    g.moetOpnieuwBesluiten = true := by
  simp_all [geldig, moetOpnieuwBesluiten]

/-- Art. 278a lid 4 en 281 lid 2: is op deze dag indeplaatsstelling mogelijk? Als een aanwijzing niet is opgevolgd of de termijn is
verstreken. Zonder termijn is er op grond van art. 281 geen ingrijpen. -/
@[artikel "278a" 4, artikel "281" 2]
def indeplaatsstellingMogelijk (g : Vernietigingsgevolg) (dag : Dag) : Bool :=
  g.aanwijzing == some false ||
    (g.moetOpnieuwBesluiten && g.termijn.any (· < dag) && !g.termijn.any (fun t => g.nieuwBesluit.any (· ≤ t)) &&
      !g.nieuwBesluit.any (· ≤ dag))

/-- Een plicht zonder termijn is niet af te dwingen langs deze weg. -/
theorem zonderTermijn (g : Vernietigingsgevolg) (dag : Dag) (h : g.termijn = none) (ha : g.aanwijzing = none) :
    g.indeplaatsstellingMogelijk dag = false := by simp [indeplaatsstellingMogelijk, h, ha]

end Vernietigingsgevolg

/-- Art. 278a lid 4 en 281 lid 2: art. 124–124h gelden overeenkomstig. Hier: het verzuim telt als medebewind dat niet is uitgevoerd, zodat
`Indeplaatsstelling.magUitvoeren` ook hier de spoed, de termijn en het alsnog voorzien toetst. -/
@[artikel "278a" 4, artikel "281" 2]
def naVernietigingIngrijpen (g : Vernietigingsgevolg) (i : Indeplaatsstelling) (dag : Dag) : Bool :=
  g.indeplaatsstellingMogelijk dag && i.magUitvoeren dag

/-- Art. 278a lid 5: worden besluiten op grond van het vernietigde voorschrift meevernietigd? Alleen als het koninklijk besluit dat bepaalt en
het vernietigde besluit van algemene strekking was. -/
@[artikel "278a" 5]
def art278a_lid5_meevernietigd (algemeneStrekking bepaaldInKoninklijkBesluit opGrondOfTerUitvoering : Bool) : Bool :=
  algemeneStrekking && bepaaldInKoninklijkBesluit && opGrondOfTerUitvoering

/-- Een vergunning op grond van een vernietigde verordening vervalt dus niet vanzelf. -/
theorem art278a_nietVanzelf (a u : Bool) : art278a_lid5_meevernietigd a false u = false := by simp [art278a_lid5_meevernietigd]

/-! ## Beroep (art. 281a) -/

/-- De toezichtsbesluiten waarover de vraag naar beroep speelt (art. 281a). -/
@[artikel "281a"]
inductive Toezichtsbesluit where
  /-- Vernietiging bij koninklijk besluit (art. 268 lid 1). -/
  | vernietiging268
  /-- Vernietiging van een besluit van een commissie (art. 85 lid 2). -/
  | vernietiging85
  /-- Schorsing bij koninklijk besluit, of door een orgaan van de gemeente. -/
  | schorsing
  deriving DecidableEq, Repr

/-- Art. 281a: een belanghebbende kan beroep instellen "in afwijking van" art. 8:4 lid 1 onder d Awb. Schorsing staat er niet bij, dus
daarvoor blijft de Awb gelden: geen beroep. -/
@[artikel "281a"]
def Toezichtsbesluit.beroepMogelijk (t : Toezichtsbesluit) (belanghebbende : Bool) (b : Awb.BeroepenBesluit) : Bool :=
  belanghebbende && (t != .schorsing || b.vatbaar)

vereist AlgemeneWetBestuursrecht art "8:4" lid 1 voor Toezichtsbesluit.beroepMogelijk omdat "onder d: anders geen beroep tegen schorsing of vernietiging"

/-- Tegen vernietiging staat beroep open, tegen schorsing niet, hoe lang die ook duurt. -/
theorem Toezichtsbesluit.schorsingGeenBeroep (b : Awb.BeroepenBesluit) (h : Awb.Beroepsuitsluiting.schorsingOfVernietiging ∈ b.uitsluitingen) :
    Toezichtsbesluit.vernietiging268.beroepMogelijk true b = true ∧ Toezichtsbesluit.schorsing.beroepMogelijk true b = false := by
  have hx : b.vatbaar = false := by
    have : b.uitsluitingen.all (fun u => !u.geenBeroep || (u.wijktVoorBijlage && b.inHoofdstuk2) ||
        (u == .voorschrift && b.voorschriftInHoofdstuk2)) = false := by
      rw [List.all_eq_false]
      exact ⟨_, h, by simp [Awb.Beroepsuitsluiting.geenBeroep, Awb.Beroepsuitsluiting.wijktVoorBijlage]⟩
    simp [Awb.BeroepenBesluit.vatbaar, this]
  simp [beroepMogelijk, hx, bne]

end Wetgeving.Gemeentewet

import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.AdministratiefBeroep
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Horen
import Wetgeving.Rijk.Provinciewet.H10.GedeputeerdeStaten

/-!
# Provinciewet, hoofdstuk X en XI: administratieve geschillen (art. 168–172 en 180)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Deze regels gelden als een wet gedeputeerde staten of de commissaris een geschil laat beslissen, zoals bij administratief beroep. Zij vullen afdeling 7.3 Awb aan. De Gemeentewet heeft geen tegenhanger.
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 168–170 en 180: welke regels gelden -/

/-- Een zaak waarin de provincie beslist. -/
@[artikel "168", artikel "170", artikel "180"]
inductive Zaak where
  /-- Art. 168: een administratief geschil dat gedeputeerde staten beslissen. -/
  | geschilGS
  /-- Art. 170: het provinciebestuur heeft behandeling volgens de verordening voorgeschreven. -/
  | voorgeschreven
  /-- Art. 180: een administratief geschil dat de commissaris beslist. -/
  | geschilCommissaris
  | andere
  deriving DecidableEq, Repr

/-- Art. 168, 170 en 180: geldt de verordening van provinciale staten over de behandeling? -/
@[artikel "168", artikel "170", artikel "180"]
def Zaak.volgensVerordening : Zaak → Bool
  | .andere => false
  | .geschilGS | .voorgeschreven | .geschilCommissaris => true

/-- Art. 171 lid 1: wordt de zaak door een kamer behandeld? Alleen bij gedeputeerde staten; art. 180 noemt voor de commissaris art. 168 tot en met 170, niet 171 en 172. -/
@[artikel "171" 1, artikel "180"]
def Zaak.inKamer : Zaak → Bool
  | .geschilGS | .voorgeschreven => true
  | .geschilCommissaris | .andere => false

/-- **De commissaris beslist altijd zelf en kan een zaak niet kort afdoen**: kamers en vereenvoudigde behandeling zijn er alleen bij gedeputeerde staten. -/
theorem zaak_commissaris (z : Zaak) : (z.volgensVerordening = true ∧ z.inKamer = false) ↔ z = .geschilCommissaris := by cases z <;> decide

/-! ## Art. 169: getuigen en deskundigen -/

/-- Iemand die in de zaak wordt gehoord (art. 169). -/
@[artikel "169" 2, artikel "169" 3, artikel "169" 4]
structure Gehoorde where
  /-- Lid 2: opgeroepen, met of zonder verzoek van een belanghebbende. -/
  opgeroepen : Bool
  /-- Lid 3: een ambts- of beroepsgeheim. -/
  geheim : Bool := false
  verschenen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 169 lid 3: moet hij komen? Een beroepsgeheim ontslaat daar niet van: de verschoning gaat over het getuigen. -/
@[artikel "169" 3]
def Zaak.moetVerschijnen (z : Zaak) (g : Gehoorde) : Bool := z.volgensVerordening && g.opgeroepen

/-- Art. 169 lid 3: moet hij getuigen, of als deskundige zijn diensten verlenen? "behoudens verschoning wegens ambts- of beroepsgeheim". -/
@[artikel "169" 3]
def Zaak.moetVerklaren (z : Zaak) (g : Gehoorde) : Bool := z.moetVerschijnen g && !g.geheim

/-- Art. 169 lid 4: kan hij door de openbare macht worden gehaald? Als hij wettelijk is opgeroepen en niet kwam. -/
@[artikel "169" 4]
def Zaak.kanWordenGehaald (z : Zaak) (g : Gehoorde) : Bool := z.moetVerschijnen g && !g.verschenen

/-- Art. 169 lid 5: heeft hij recht op reis- en verblijfkosten en tijdsverzuim uit de provinciale kas? Als hij is opgeroepen en erom vraagt. -/
@[artikel "169" 5]
def Zaak.vergoeding (z : Zaak) (g : Gehoorde) (verlangt : Bool) : Bool := z.volgensVerordening && g.opgeroepen && verlangt

/-- **De provincie kan een getuige dwingen, waar de Awb alleen toelaat dat een partij er een meebrengt.** Art. 169 vult art. 7:22 Awb aan: ook zonder verzoek van een belanghebbende kan iemand worden opgeroepen en zelfs worden gehaald. -/
theorem art169_strengerDanAwb (z : Zaak) (h : z.volgensVerordening = true) (g v : Bool) : Awb.art7_8_kanHoren false v = false ∧ z.moetVerschijnen ⟨true, g, true⟩ = true ∧ z.moetVerklaren ⟨true, g, true⟩ = !g ∧
    z.kanWordenGehaald ⟨true, g, false⟩ = true ∧ z.kanWordenGehaald ⟨true, g, true⟩ = false ∧ z.kanWordenGehaald ⟨false, g, false⟩ = false ∧ z.vergoeding ⟨true, g, true⟩ v = v ∧ z.vergoeding ⟨false, g, true⟩ v = false := by
  simp [Awb.art7_8_kanHoren, Zaak.moetVerschijnen, Zaak.moetVerklaren, Zaak.kanWordenGehaald, Zaak.vergoeding, h]

/-- In een gewone procedure kan de provincie niemand dwingen te komen. -/
theorem art169_andereZaak (g : Gehoorde) : Zaak.andere.moetVerschijnen g = false ∧ Zaak.andere.kanWordenGehaald g = false ∧ Zaak.andere.vergoeding g true = false := ⟨rfl, rfl, rfl⟩

/-! ## Art. 171: kamers -/

/-- Een kamer van gedeputeerde staten (art. 171 lid 2). `P`: personen. -/
@[artikel "171" 1, artikel "171" 2]
structure Kamer (P : Type) where
  voorzitter : P
  overigeLeden : List P
  deriving DecidableEq, Repr

/-- Alle leden van de kamer. -/
@[artikel "171" 2]
def Kamer.leden {P : Type} (k : Kamer P) : List P := k.voorzitter :: k.overigeLeden

/-- Art. 171 lid 1 en 2: ten minste drie leden, uit het college; de commissaris kan er alleen "als voorzitter" bij horen. -/
@[artikel "171" 1, artikel "171" 2]
def Kamer.inOrde {P : Type} [DecidableEq P] (k : Kamer P) (c : College P) : Bool := decide (3 ≤ k.leden.length) && k.leden.all c.leden.contains && !k.overigeLeden.contains c.commissaris

/-- Twee leden is te weinig, een buitenstaander mag niet, en de commissaris is voorzitter of zit er niet in. **In een provincie met drie gedeputeerden kan er maar één kamer zonder overlap zijn.** -/
theorem kamer_elkeEis : let c : College Nat := ⟨0, [1, 2, 3]⟩
    (Kamer.mk 0 [1, 2]).inOrde c = true ∧ (Kamer.mk 1 [2, 3]).inOrde c = true ∧ (Kamer.mk 1 [2]).inOrde c = false ∧ (Kamer.mk 1 [0, 2]).inOrde c = false ∧ (Kamer.mk 1 [2, 9]).inOrde c = false := by decide

/-- Hoe de zaak in de kamer wordt behandeld (art. 171 lid 4). -/
@[artikel "171" 4]
inductive Behandeling where
  | meervoudig | enkelvoudig
  deriving DecidableEq, Repr

/-- Art. 171 lid 4: een lid alleen behandelt de zaak als de voorzitter haar eenvoudig vindt en opdraagt, en het lid haar niet terugwijst. -/
@[artikel "171" 4]
def art171_lid4_behandeling (voorzitterVindtEenvoudig opgedragen lidWijstTerug : Bool) : Behandeling := if voorzitterVindtEenvoudig && opgedragen && !lidWijstTerug then .enkelvoudig else .meervoudig

/-- Art. 171 lid 5: geldt wat krachtens art. 168 en 169 is bepaald ook in de kamer? Voor beide soorten behandeling. -/
@[artikel "171" 5]
def art171_lid5_regelsGelden (_ : Behandeling) (z : Zaak) : Bool := z.volgensVerordening

/-- Art. 171 lid 6: is de uitspraak goed ondertekend? Door de voorzitter of het ene lid, en mede door wie als griffier optreedt. Zij geldt als uitspraak van gedeputeerde staten. -/
@[artikel "171" 6]
def art171_lid6_ondertekend (doorVoorzitterOfLid doorGriffier : Bool) : Option Orgaan := if doorVoorzitterOfLid && doorGriffier then some .gedeputeerdeStaten else none

/-- Elk van de drie voorwaarden is nodig om één lid te laten beslissen; het lid zelf heeft het laatste woord. Een kameruitspraak is er een van het hele college. -/
theorem art171_enkelvoudig (e o t : Bool) (b : Behandeling) (z : Zaak) : (art171_lid4_behandeling e o t = .enkelvoudig ↔ e = true ∧ o = true ∧ t = false) ∧ art171_lid6_ondertekend true true = some .gedeputeerdeStaten ∧
    art171_lid6_ondertekend true false = none ∧ art171_lid6_ondertekend false true = none ∧ art171_lid5_regelsGelden b z = z.volgensVerordening := by cases e <;> cases o <;> cases t <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- Art. 171 lid 3: wie samenstelling en werkzaamheden van de kamers regelt. -/
@[artikel "171" 3]
def art171_lid3_regelt : Orgaan := .gedeputeerdeStaten

/-- De behandeling zelf regelen provinciale staten in een verordening (art. 168), de indeling in kamers het college. -/
theorem art171_lid3_naastArt168 : art171_lid3_regelt = .gedeputeerdeStaten ∧ art171_lid3_regelt ≠ .staten := by decide

/-! ## Art. 172: kort afdoen en verzet -/

/-- Waarom een zaak zonder hoorzitting kan worden afgedaan (art. 172 lid 1). -/
@[artikel "172" 1]
structure Kennelijk where
  nietOntvankelijk : Bool := false
  /-- a. -/
  ongegrond : Bool := false
  /-- b: het aangevallen besluit kan kennelijk niet in stand blijven. -/
  besluitHoudtGeenStand : Bool := false
  /-- c: het besluit is ingetrokken of gewijzigd, en aan de bezwaren is kennelijk tegemoetgekomen. -/
  tegemoetgekomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 172 lid 1: mag de voorzitter van de kamer of het ene lid zo uitspraak doen? -/
@[artikel "172" 1]
def Kennelijk.kortAfdoen (k : Kennelijk) : Bool := k.nietOntvankelijk || k.ongegrond || k.besluitHoudtGeenStand || k.tegemoetgekomen

/-- **Een gemeente kan verliezen zonder te zijn gehoord.** Volgens art. 7:16 en 7:17 Awb moet in administratief beroep worden gehoord als het beroep kennelijk gegrond is; art. 172 lid 1 onder b zet die plicht opzij. Bij een kennelijk ongegrond beroep
laat ook de Awb het horen achterwege. -/
theorem art172_zonderHoren : (Kennelijk.mk false false true false).kortAfdoen = true ∧ Awb.art7_16_horen {} = true ∧ (Kennelijk.mk false true false false).kortAfdoen = true ∧ Awb.art7_16_horen { kennelijkOngegrond := true } = false ∧
    (Kennelijk.mk true false false false).kortAfdoen = true ∧ (Kennelijk.mk false false false true).kortAfdoen = true ∧ Awb.art7_16_horen { volledigTegemoet := true } = true ∧ ({} : Kennelijk).kortAfdoen = false := by decide

/-- Art. 172 lid 2: het voornemen is aan de belanghebbenden bekendgemaakt, met een kennisgeving over het verzet. -/
@[artikel "172" 2]
def art172_lid2_voornemenInOrde (bekendgemaakt noemtVerzet : Bool) : Bool := bekendgemaakt && noemtVerzet

/-- Art. 172 lid 3: de laatste dag voor schriftelijk verzet: veertien dagen na de bekendmaking. -/
@[artikel "172" 3]
def art172_lid3_uiterlijk (bekendmaking : Dag) : Option Dag := AlgemeneTermijnenwet.einddag bekendmaking (.dagen 14)

/-- Wie op het verzet beslist. -/
@[artikel "172" 3]
inductive Verzetsorgaan where
  | gedeputeerdeStaten
  /-- De kamer waaruit het ene lid is aangewezen. -/
  | kamer
  deriving DecidableEq, Repr

/-- Art. 172 lid 3: bij een voornemen van de voorzitter van een kamer gaat het verzet naar gedeputeerde staten, bij dat van een enkelvoudig lid naar zijn kamer. -/
@[artikel "172" 3]
def Behandeling.verzetBij : Behandeling → Verzetsorgaan
  | .meervoudig => .gedeputeerdeStaten
  | .enkelvoudig => .kamer

/-- Art. 172 lid 4: moet de indiener vooraf worden gehoord, in het openbaar en met inzage? Als hij daarom vroeg, tenzij het verzet al gegrond wordt gevonden. -/
@[artikel "172" 4]
def art172_lid4_horen (gevraagd verzetGegrond : Bool) : Bool := gevraagd && !verzetGegrond

/-- **Wie bezwaar heeft tegen de korte weg, krijgt altijd een ander gremium**: nooit beslist dezelfde persoon alleen over het verzet. De termijn is twee weken; op 24 december kondigt men dus aan tot en met 7 januari. -/
theorem art172_verzet (b : Behandeling) (g v m n : Bool) : (b.verzetBij = .kamer ↔ b = .enkelvoudig) ∧ art172_lid4_horen g v = (g && !v) ∧ art172_lid2_voornemenInOrde m n = (m && n) ∧
    art172_lid3_uiterlijk (Datum.nr ⟨2026, 12, 24⟩) = some (Datum.nr ⟨2027, 1, 7⟩) := ⟨by cases b <;> decide, rfl, rfl, by decide +kernel⟩

/-- Art. 172 lid 5: de rest van het verzet staat in de verordening van art. 168; die moet dus over behandeling én verzet gaan. -/
@[artikel "172" 5, artikel "168"]
def art168_verordeningVolledig (behandeling verzet : Bool) : Bool := behandeling && verzet

/-- Een verordening die over het verzet zwijgt, is niet af. -/
theorem art168_verordening (a b : Bool) : art168_verordeningVolledig a b = true ↔ a = true ∧ b = true := by simp [art168_verordeningVolledig]

/-- Beslist de provincie over een besluit van een gemeente, dan heeft zij als andere rechtspersoon zestien weken (art. 7:24 Awb), en over een eigen besluit zes. De Provinciewet verandert die termijn niet. -/
theorem geschil_beslistermijn (e : Dag) : (Awb.beslistermijnBeroep e .andereRechtspersoon).weken_ = 16 ∧ (Awb.beslistermijnBeroep e (.zelfdeRechtspersoon false)).weken_ = 6 ∧ Zaak.geschilGS.volgensVerordening = true := ⟨rfl, rfl, rfl⟩

end Wetgeving.Provinciewet

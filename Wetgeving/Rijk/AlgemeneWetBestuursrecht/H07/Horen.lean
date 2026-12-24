import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar

/-!
# Awb, hoofdstuk 7: de hoorzitting in bezwaar en administratief beroep

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 7:4–7:9 en 7:16–7:23.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

De regels voor bezwaar (afdeling 7.2) en administratief beroep (afdeling 7.3) zijn hier vrijwel gelijk. Gedeelde regels
staan er één keer, met beide artikelnummers. Waar zij verschillen, staat dat erbij.
-/

namespace Wetgeving.Awb

/-! ## Uitnodigen en afzien van horen -/

/-- Wie van het horen op de hoogte moet worden gesteld (art. 7:2 lid 2 en 7:16 lid 2). -/
@[artikel "7:2" 2, artikel "7:16" 2]
inductive Uitgenodigde where
  /-- De indiener van het bezwaar- of beroepschrift. -/
  | indiener
  /-- Een belanghebbende die bij de voorbereiding een zienswijze gaf. In administratief beroep ook wie dat bij de
  behandeling van het bezwaar deed. -/
  | gafZienswijze
  /-- Het bestuursorgaan dat het besluit nam. -/
  | bestuursorgaan
  /-- Een andere belanghebbende. Hij heeft het recht om te worden gehoord, maar hoeft geen bericht te krijgen. -/
  | anderBelanghebbende
  deriving DecidableEq, Repr

/-- Art. 7:2 lid 2: het bericht in bezwaar. -/
@[artikel "7:2" 2]
def art7_2_lid2_bericht : Uitgenodigde → Bool
  | .indiener | .gafZienswijze => true
  | .bestuursorgaan | .anderBelanghebbende => false

/-- Art. 7:16 lid 2: het bericht in administratief beroep; ook het bestuursorgaan krijgt het. -/
@[artikel "7:16" 2]
def art7_16_lid2_bericht : Uitgenodigde → Bool
  | .indiener | .gafZienswijze | .bestuursorgaan => true
  | .anderBelanghebbende => false

/-- Art. 7:17: gronden om in administratief beroep van horen af te zien: a–d van art. 7:3, maar niet grond e. -/
@[artikel "7:17"]
def art7_17_magAfzien (u : Hooruitzondering) : Bool :=
  art7_3_magAfzien { u with volledigTegemoet := false }

/-- Art. 7:16 lid 1 met 7:17: moet het beroepsorgaan de belanghebbende laten horen? -/
@[artikel "7:16" 1, artikel "7:17"]
def art7_16_horen (u : Hooruitzondering) : Bool := !art7_17_magAfzien u

/-- Wie volledig gelijk krijgt, hoeft in bezwaar niet te worden gehoord, in administratief beroep wel. -/
theorem art7_17_volledigTegemoet :
    art7_2_horen { volledigTegemoet := true } = false ∧ art7_16_horen { volledigTegemoet := true } = true := by decide

/-! ## Stukken (art. 7:4 en 7:18) -/

/-- Art. 7:4 lid 1 en 7:18 lid 1: nadere stukken kunnen tot tien dagen voor het horen worden ingediend. -/
@[artikel "7:4" 1, artikel "7:18" 1]
def art7_4_lid1_stukOpTijd (horen ingediend : Dag) : Bool := decide (ingediend + 10 ≤ horen)

/-- Waarom een stuk niet ter inzage ligt (art. 7:4 lid 5–8 en 7:18 lid 5–8). -/
@[artikel "7:4", artikel "7:18"]
structure Geheimhouding where
  /-- Lid 6: geheimhouding is om gewichtige redenen geboden (oordeel). -/
  gewichtigeRedenen : Bool
  /-- Lid 7: volgens de Wet open overheid zou een verzoek om deze informatie moeten worden ingewilligd. -/
  openbaarVolgensWoo : Bool
  /-- Lid 6, tweede zin: van de geheimhouding is mededeling gedaan. -/
  meegedeeld : Bool
  /-- Lid 8: de reden is vrees voor schade aan de gezondheid van een belanghebbende. -/
  gezondheid : Bool := false
  deriving DecidableEq, Repr

vereist WetOpenOverheid voor Geheimhouding omdat "art. 7:4 lid 7 en 7:18 lid 7: wat openbaar moet worden gemaakt"

/-- Art. 7:4 lid 6 en 7 en 7:18 lid 6 en 7: het stuk mag achterwege blijven. Wat volgens de Wet open overheid openbaar
is, kan nooit geheim blijven. -/
@[artikel "7:4" 6, artikel "7:4" 7, artikel "7:18" 6, artikel "7:18" 7]
def Geheimhouding.toegestaan (g : Geheimhouding) : Bool := g.gewichtigeRedenen && !g.openbaarVolgensWoo && g.meegedeeld

/-- Art. 7:4 lid 8 en 7:18 lid 8: bij gezondheidsredenen kan inzage worden voorbehouden aan een gemachtigde die advocaat
of arts is. -/
@[artikel "7:4" 8, artikel "7:18" 8]
def Geheimhouding.alleenGemachtigde (g : Geheimhouding) (gemachtigdeAdvocaatOfArts : Bool) : Bool :=
  g.toegestaan && g.gezondheid && gemachtigdeAdvocaatOfArts

/-- Een stuk in het hoordossier. -/
structure Hoorstuk where
  /-- De eerste dag waarop het ter inzage ligt. -/
  terInzageVanaf : Option Dag
  geheim : Option Geheimhouding := none
  deriving DecidableEq, Repr

/-- Art. 7:4 lid 2, 5 en 6 en 7:18 lid 2, 5 en 6: het stuk ligt ten minste een week voor het horen ter inzage, tenzij de
belanghebbenden ermee instemmen dat dat niet gebeurt, of het geheim mag blijven. -/
@[artikel "7:4" 2, artikel "7:4" 5, artikel "7:18" 2, artikel "7:18" 5]
def Hoorstuk.inOrde (horen : Dag) (instemmingAchterwege : Bool) (s : Hoorstuk) : Bool :=
  instemmingAchterwege || s.geheim.any (·.toegestaan) || s.terInzageVanaf.any fun d => decide (d + weken 1 ≤ horen)

/-- De oproeping (art. 7:4 lid 3 en 7:18 lid 3). -/
@[artikel "7:4" 3, artikel "7:18" 3]
structure Hooroproep where
  gewezenOpNadereStukken : Bool
  /-- Waar en wanneer de stukken ter inzage liggen. -/
  plaatsEnTijdInzage : Bool
  deriving DecidableEq, Repr

@[artikel "7:4" 3, artikel "7:18" 3]
def Hooroproep.volledig (o : Hooroproep) : Bool := o.gewezenOpNadereStukken && o.plaatsEnTijdInzage

/-- Art. 7:4 lid 4 en 7:18 lid 4: de vergoeding voor afschriften is ten hoogste de kosten. -/
@[artikel "7:4" 4, artikel "7:18" 4]
def art7_4_lid4_vergoedingToegestaan (gevraagd kosten : Nat) : Bool := decide (gevraagd ≤ kosten)

/-! ## Wie hoort, en hoe (art. 7:5–7:9 en 7:19–7:23) -/

/-- Wie in bezwaar hoort (art. 7:5 lid 1). -/
@[artikel "7:5" 1]
inductive Art7_5_Hoorder where
  /-- Aanhef: (mede) het bestuursorgaan zelf, de voorzitter of een lid ervan. -/
  | bestuursorgaan
  /-- a: één persoon. -/
  | een (betrokkenBijVoorbereiding : Bool)
  /-- b: meer personen: het aantal, hoeveel van hen bij de voorbereiding waren betrokken, en of de leider dat was. -/
  | meer (aantal betrokken : Nat) (leiderBetrokken : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:5 lid 1: deze hoorder is toegestaan. -/
@[artikel "7:5" 1]
def Art7_5_Hoorder.toegestaan : Art7_5_Hoorder → Bool
  | .bestuursorgaan => true
  | .een betrokken => !betrokken
  | .meer aantal betrokken leiderBetrokken => decide (2 ≤ aantal) && decide (2 * betrokken < aantal) && !leiderBetrokken

/-- Een wethouder die het besluit zelf voorbereidde, mag horen; de ambtenaar die dat deed niet. -/
example : Art7_5_Hoorder.bestuursorgaan.toegestaan = true ∧ (Art7_5_Hoorder.een true).toegestaan = false := by decide

/-- Wie in administratief beroep hoort (art. 7:19 lid 1 en 2). -/
@[artikel "7:19" 1, artikel "7:19" 2]
inductive Art7_19_Hoorder where
  | beroepsorgaan
  /-- Een adviescommissie, opgedragen bij of krachtens de wet, met ten minste zoveel leden van buiten het beroepsorgaan.
  -/
  | commissie (bijOfKrachtensWet : Bool) (externeLeden : Nat)
  deriving DecidableEq, Repr

@[artikel "7:19" 1, artikel "7:19" 2]
def Art7_19_Hoorder.toegestaan : Art7_19_Hoorder → Bool
  | .beroepsorgaan => true
  | .commissie wet extern => wet && decide (1 ≤ extern)

/-- Art. 7:5 lid 2: in bezwaar beslist het bestuursorgaan (of de commissie, art. 7:13 lid 4) of het horen openbaar is,
tenzij een wettelijk voorschrift dat bepaalt. -/
@[artikel "7:5" 2]
def art7_5_lid2_openbaar (bijVoorschrift : Option Bool) (besluitBestuursorgaan : Bool) : Bool :=
  bijVoorschrift.getD besluitBestuursorgaan

/-- Art. 7:19 lid 3: in administratief beroep is het horen openbaar, tenzij het beroepsorgaan op verzoek van een
belanghebbende of ambtshalve om gewichtige redenen anders beslist. -/
@[artikel "7:19" 3]
def art7_19_lid3_openbaar (andersBeslist verzoekBelanghebbende gewichtigeRedenen : Bool) : Bool :=
  !(andersBeslist && (verzoekBelanghebbende || gewichtigeRedenen))

/-- Hoe er is gehoord (art. 7:6 en 7:20). -/
@[artikel "7:6", artikel "7:20"]
structure Hoorwijze where
  /-- Lid 1: in elkaars aanwezigheid. -/
  gezamenlijk : Bool
  /-- Lid 2: aannemelijk is dat gezamenlijk horen een zorgvuldige behandeling belemmert, of dat er geheime feiten bekend
  worden. -/
  redenVoorAfzonderlijk : Bool := false
  /-- Lid 3: ieder is op de hoogte gesteld van wat buiten zijn aanwezigheid is gezegd. -/
  opDeHoogteGesteld : Bool := false
  /-- Lid 4: dat is om gewichtige redenen achterwege gebleven. Daarvoor gelden dezelfde regels als voor stukken. -/
  geheim : Option Geheimhouding := none
  deriving DecidableEq, Repr

@[artikel "7:6" 1, artikel "7:6" 2, artikel "7:6" 3, artikel "7:6" 4, artikel "7:20" 1, artikel "7:20" 2,
  artikel "7:20" 3, artikel "7:20" 4]
def Hoorwijze.toegestaan (h : Hoorwijze) : Bool :=
  h.gezamenlijk || (h.redenVoorAfzonderlijk && (h.opDeHoogteGesteld || h.geheim.any (·.toegestaan)))

/-- Art. 7:8 en 7:22: een meegebrachte getuige of deskundige kan op verzoek worden gehoord. Het artikel geeft een
bevoegdheid; of ook een weigering mogelijk is, hangt af van de zorgvuldigheid. -/
@[artikel "7:8", artikel "7:22"]
def art7_8_kanHoren (meegebracht verzoekBelanghebbende : Bool) : Bool := meegebracht && verzoekBelanghebbende

/-- Art. 7:9 en 7:23: feiten die pas na het horen bekend worden en van aanmerkelijk belang kunnen zijn, vragen een
mededeling en een nieuwe gelegenheid om te worden gehoord. -/
@[artikel "7:9", artikel "7:23"]
def art7_9_opnieuwHoren (naHorenBekend aanmerkelijkBelang : Bool) : Bool := naHorenBekend && aanmerkelijkBelang

/-- Een hoorzitting. -/
structure Hoorzitting where
  dag : Dag
  oproep : Hooroproep
  stukken : List Hoorstuk
  /-- Belanghebbenden stemmen ermee in dat stukken niet ter inzage liggen. -/
  instemmingGeenInzage : Bool := false
  /-- De uitkomst van `Art7_5_Hoorder.toegestaan` of `Art7_19_Hoorder.toegestaan`. -/
  hoorderToegestaan : Bool
  wijze : Hoorwijze
  /-- Art. 7:7 en 7:21. -/
  verslag : Bool
  /-- Art. 7:9 en 7:23: er kwamen belangrijke nieuwe feiten, en is daarover opnieuw gehoord? -/
  nieuweFeiten : Bool := false
  opnieuwGehoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:4–7:9 en 7:18–7:23: de hoorzitting voldoet. -/
@[artikel "7:4", artikel "7:5", artikel "7:6", artikel "7:7", artikel "7:9", artikel "7:18", artikel "7:19",
  artikel "7:20", artikel "7:21", artikel "7:23"]
def Hoorzitting.voldoet (h : Hoorzitting) : Bool :=
  h.oproep.volledig && h.stukken.all (·.inOrde h.dag h.instemmingGeenInzage) && h.hoorderToegestaan &&
    h.wijze.toegestaan && h.verslag && (!h.nieuweFeiten || h.opnieuwGehoord)

end Wetgeving.Awb

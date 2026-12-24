import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, titel 9.1: klachtbehandeling door een bestuursorgaan

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 9:1–9:16.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-! ## Afdeling 9.1.1: algemene bepalingen -/

/-- Van wie een gedraging komt (art. 9:1). -/
@[artikel "9:1" 1, artikel "9:1" 2]
inductive Gedraging where
  | bestuursorgaan
  /-- Een persoon, die wel of niet onder de verantwoordelijkheid van het bestuursorgaan werkt. -/
  | persoon (onderVerantwoordelijkheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 9:1: ieder kan klagen over de gedraging van een bestuursorgaan, ook als zij een ander trof. Wat een medewerker
doet, geldt als gedraging van het orgaan. -/
@[artikel "9:1" 1, artikel "9:1" 2]
def Gedraging.klachtMogelijk : Gedraging → Bool
  | .bestuursorgaan => true
  | .persoon v => v

/-- Art. 9:2: ook mondelinge klachten vragen een behoorlijke behandeling (oordeel). De vaste procedure van afdeling
9.1.2 geldt daarvoor niet. -/
@[artikel "9:2"]
def art9_2_voldaan (_schriftelijk behoorlijkBehandeld : Bool) : Bool := behoorlijkBehandeld

/-- Art. 9:3: tegen een besluit over de behandeling van een klacht staat geen beroep open. -/
@[artikel "9:3"]
def art9_3_beroepMogelijk (overKlachtbehandeling overigensMogelijk : Bool) : Bool :=
  !overKlachtbehandeling && overigensMogelijk

/-! ## Afdeling 9.1.2: klaagschriften -/

/-- Een klacht (art. 9:4). -/
@[artikel "9:4"]
structure Klacht where
  schriftelijk : Bool
  /-- Lid 1: de gedraging was jegens de klager zelf. -/
  jegensKlager : Bool
  ondertekend : Bool
  naamEnAdres : Bool      -- lid 2 onder a
  dagtekening : Bool      -- lid 2 onder b
  omschrijving : Bool     -- lid 2 onder c
  /-- Lid 3 met art. 6:5 lid 3: een noodzakelijke vertaling. -/
  vertalingNodig : Bool := false
  vertaling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 9:4: de procedure van art. 9:5–9:12 geldt. Wie voor een ander klaagt, heeft er geen recht op. -/
@[artikel "9:4" 1, artikel "9:4" 2, artikel "9:4" 3]
def Klacht.procedureGeldt (k : Klacht) : Bool :=
  k.schriftelijk && k.jegensKlager && k.ondertekend && k.naamEnAdres && k.dagtekening && k.omschrijving &&
    (!k.vertalingNodig || k.vertaling)

/-- Art. 9:5: is de klager tevredengesteld, dan hoeft de procedure niet verder. -/
@[artikel "9:5"]
def art9_5_procedureLoopt (procedureGeldt naarTevredenheidTegemoet : Bool) : Bool :=
  procedureGeldt && !naarTevredenheidTegemoet

/-- Art. 9:6: de ontvangst wordt schriftelijk bevestigd. Art. 9:15 lid 1: met de melding dat een persoon of commissie
adviseert, als dat zo is. -/
@[artikel "9:6", artikel "9:15" 1]
def ontvangstbevestigingInOrde (schriftelijk adviesprocedure adviseurGemeld : Bool) : Bool :=
  schriftelijk && (!adviesprocedure || adviseurGemeld)

/-- Art. 9:7: wie bij de gedraging was betrokken, behandelt de klacht niet, tenzij die gaat over het bestuursorgaan
zelf, de voorzitter of een lid. -/
@[artikel "9:7" 1, artikel "9:7" 2]
def art9_7_magBehandelen (betrokkenBijGedraging gedragingVanOrgaanVoorzitterOfLid : Bool) : Bool :=
  !betrokkenBijGedraging || gedragingVanOrgaanVoorzitterOfLid

/-- Wat over de gedraging bekend is en de behandelplicht kan wegnemen (art. 9:8). -/
@[artikel "9:8"]
structure Klachtbeletsel where
  /-- Lid 1 onder a: al eerder volgens de regels behandeld. -/
  eerderBehandeld : Bool := false
  /-- Lid 1 onder b: de dag van de gedraging en van de indiening. -/
  gedraging : Dag
  ingediend : Dag
  /-- Lid 1 onder c: de klager had bezwaar kunnen maken. -/
  bezwaarHadGekund : Bool := false
  /-- Lid 1 onder d: de klager kan beroep instellen, of kon dat. -/
  beroepKan : Bool := false
  beroepKon : Bool := false
  /-- Lid 1 onder d: de gedraging is het niet tijdig nemen van een besluit. -/
  nietTijdigBesluit : Bool := false
  /-- Lid 1 onder e: een andere rechter dan de bestuursrechter oordeelt of oordeelde erover. -/
  andereRechter : Bool := false
  /-- Lid 1 onder f: een opsporingsonderzoek op bevel van de officier, of een vervolging, loopt over de gedraging of
  over het strafbare feit waarbij zij hoort. -/
  strafonderzoek : Bool := false
  /-- Lid 2: het belang van de klager of het gewicht van de gedraging is kennelijk onvoldoende. -/
  kennelijkOnvoldoendeBelang : Bool := false
  deriving DecidableEq, Repr

/-- Art. 9:8 lid 1 en 2: het bestuursorgaan hoeft de klacht niet te behandelen. Het mag dat nog wel. De uitzondering
voor niet tijdig beslissen staat bij "kan worden ingesteld" en geldt dus niet als beroep niet meer kan. -/
@[artikel "9:8" 1, artikel "9:8" 2]
def Klachtbeletsel.nietVerplicht (b : Klachtbeletsel) : Bool :=
  b.eerderBehandeld || decide (Kalender.jarenLater b.gedraging 1 < b.ingediend) || b.bezwaarHadGekund ||
    (b.beroepKan && !b.nietTijdigBesluit) || b.beroepKon || b.andereRechter || b.strafonderzoek ||
    b.kennelijkOnvoldoendeBelang

/-- Klagen over traag beslissen kan, ook al staat daartegen beroep open. Klagen over het besluit zelf hoeft niet te
worden behandeld. -/
example :
    ({ gedraging := 100, ingediend := 120, beroepKan := true, nietTijdigBesluit := true } :
      Klachtbeletsel).nietVerplicht = false ∧
    ({ gedraging := 100, ingediend := 120, beroepKan := true } : Klachtbeletsel).nietVerplicht = true := by
  set_option maxRecDepth 8000 in decide

/-- Art. 9:8 lid 3: bij niet behandelen hoort de klager dat binnen vier weken na ontvangst, met de verwijzing naar de
ombudsman van art. 9:12 lid 2. -/
@[artikel "9:8" 3]
def art9_8_lid3_voldaan (ontvangen gemeld : Dag) (schriftelijk ombudsmanVermeld : Bool) : Bool :=
  (AlgemeneTermijnenwet.einddag ontvangen (.weken 4)).any (fun u => decide (gemeld ≤ u)) && schriftelijk &&
    ombudsmanVermeld

/-- Art. 9:9: degene over wie wordt geklaagd, krijgt het klaagschrift met de bijlagen. -/
@[artikel "9:9"]
def art9_9_voldaan (klaagschriftGezonden stukkenGezonden : Bool) : Bool := klaagschriftGezonden && stukkenGezonden

/-- Gronden om de klager niet te horen (art. 9:10 lid 2). -/
@[artikel "9:10" 2]
structure Klachthooruitzondering where
  kennelijkOngegrond : Bool := false       -- a
  afgezien : Bool := false                 -- b
  nietTijdigVerklaard : Bool := false      -- c
  deriving DecidableEq, Repr

/-- Wie wordt gehoord (art. 9:10 lid 1). -/
@[artikel "9:10" 1]
inductive Klachtbetrokkene where
  | klager
  /-- Degene op wiens gedraging de klacht betrekking heeft. -/
  | beklaagde
  deriving DecidableEq, Repr

/-- Art. 9:10 lid 1 en 2: moet hij de gelegenheid krijgen om te worden gehoord? De uitzonderingen gelden alleen voor de
klager. -/
@[artikel "9:10" 1, artikel "9:10" 2]
def Klachtbetrokkene.moetHoren (u : Klachthooruitzondering) : Klachtbetrokkene → Bool
  | .klager => !(u.kennelijkOngegrond || u.afgezien || u.nietTijdigVerklaard)
  | .beklaagde => true

/-- Art. 9:10 lid 3 en 9:15 lid 4: van het horen is er een verslag; bij een adviesprocedure zit dat in het rapport. -/
@[artikel "9:10" 3, artikel "9:15" 4]
def hoorverslagInOrde (gehoord verslag adviesprocedure inRapport : Bool) : Bool :=
  !gehoord || (verslag && (!adviesprocedure || inRapport))

/-- De termijn voor een klacht (art. 9:11). -/
@[artikel "9:11"]
structure Klachttermijn where
  ontvangen : Dag
  /-- Afdeling 9.1.3 is van toepassing. -/
  adviesprocedure : Bool
  /-- Lid 2: de verdaging in weken; hooguit vier. -/
  verdaagd : Nat := 0
  /-- Lid 3: verder uitstel tot en met deze dag, waarmee de klager schriftelijk instemde. -/
  uitstelTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 9:11 lid 1–3: de laatste dag: zes of tien weken na ontvangst, met verdaging en verder uitstel. -/
@[artikel "9:11" 1, artikel "9:11" 2, artikel "9:11" 3]
def Klachttermijn.uitersteDag (k : Klachttermijn) : Option Dag :=
  k.uitstelTot <|> AlgemeneTermijnenwet.einddag k.ontvangen
    (.weken ((if k.adviesprocedure then 10 else 6) + min k.verdaagd 4))

/-- Klacht ontvangen op 9 februari 2024: afhandelen uiterlijk op vrijdag 22 maart, met verdaging op vrijdag 19 april. -/
example : (Klachttermijn.uitersteDag ⟨Datum.nr ⟨2024, 2, 9⟩, false, 0, none⟩).map Kalender.datumVan =
      some ⟨2024, 3, 22⟩ ∧
    (Klachttermijn.uitersteDag ⟨Datum.nr ⟨2024, 2, 9⟩, false, 6, none⟩).map Kalender.datumVan =
      some ⟨2024, 4, 19⟩ := by
  set_option maxRecDepth 8000 in decide

/-- Art. 9:11 lid 2: van verdaging horen klager en beklaagde schriftelijk. -/
@[artikel "9:11" 2]
def art9_11_lid2_gemeld (klager beklaagde : Bool) : Bool := klager && beklaagde

/-- De afronding van de klacht (art. 9:12). -/
@[artikel "9:12"]
structure Klachtafhandeling where
  schriftelijkEnGemotiveerd : Bool
  bevindingen : Bool
  oordeel : Bool
  /-- Eventuele conclusies; `true` als er geen zijn of als zij zijn vermeld. -/
  conclusies : Bool
  /-- Lid 2: welke ombudsman, en binnen welke termijn. -/
  ombudsmanEnTermijn : Bool
  deriving DecidableEq, Repr

@[artikel "9:12" 1, artikel "9:12" 2]
def Klachtafhandeling.inOrde (a : Klachtafhandeling) : Bool :=
  a.schriftelijkEnGemotiveerd && a.bevindingen && a.oordeel && a.conclusies && a.ombudsmanEnTermijn

/-- Art. 9:12a: schriftelijke klachten worden geregistreerd en elk jaar gepubliceerd. -/
@[artikel "9:12a"]
def art9_12a_voldaan (alleSchriftelijkeGeregistreerd jaarlijksGepubliceerd : Bool) : Bool :=
  alleSchriftelijkeGeregistreerd && jaarlijksGepubliceerd

/-! ## Afdeling 9.1.3: klachtadviesprocedure -/

/-- Art. 9:13 en 9:14 lid 1: de adviesprocedure geldt als een wettelijk voorschrift of een besluit van het orgaan dat
bepaalt, en een persoon of commissie is aangewezen. -/
@[artikel "9:13", artikel "9:14" 1]
def adviesprocedureGeldt (bijVoorschriftOfBesluit aangewezen : Bool) : Bool := bijVoorschriftOfBesluit && aangewezen

/-- Art. 9:14 lid 2: instructies mogen alleen algemeen zijn, niet over één klacht. -/
@[artikel "9:14" 2]
def art9_14_lid2_instructieToegestaan (algemeen : Bool) : Bool := algemeen

/-- Wie in de adviesprocedure hoort en beslist over afzien van horen (art. 9:15 lid 2 en 3). -/
@[artikel "9:15" 2, artikel "9:15" 3]
inductive Klachthoorder where
  | adviseur
  | commissie
  /-- De voorzitter of een lid, met opdracht van de commissie. -/
  | lidMetOpdracht
  | bestuursorgaan
  deriving DecidableEq, Repr

@[artikel "9:15" 2, artikel "9:15" 3]
def Klachthoorder.bevoegd (adviesprocedure : Bool) : Klachthoorder → Bool
  | .bestuursorgaan => !adviesprocedure
  | .adviseur | .commissie | .lidMetOpdracht => adviesprocedure

/-- Art. 9:15 lid 4: het bestuursorgaan krijgt een rapport van bevindingen met het advies. -/
@[artikel "9:15" 4]
def art9_15_lid4_volledig (rapport advies : Bool) : Bool := rapport && advies

/-- Art. 9:16: wijkt het bestuursorgaan van het advies af, dan staat de reden in de conclusies en gaat het advies mee.
-/
@[artikel "9:16"]
def art9_16_voldaan (wijktAf redenVermeld adviesMeegezonden : Bool) : Bool :=
  !wijktAf || (redenVermeld && adviesMeegezonden)

end Wetgeving.Awb

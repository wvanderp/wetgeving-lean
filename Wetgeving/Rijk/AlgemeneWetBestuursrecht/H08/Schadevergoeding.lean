import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Basis.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid

/-!
# Awb, titel 8.4: schadevergoeding

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:88–8:95. Bedragen in euro.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- De oorzaak van de schade (art. 8:88 lid 1). -/
@[artikel "8:88" 1]
inductive Schadeoorzaak where
  | onrechtmatigBesluit          -- a
  /-- b: een andere onrechtmatige handeling ter voorbereiding van een onrechtmatig besluit. -/
  | voorbereidingshandeling
  | nietTijdigBesluit            -- c
  /-- d: een andere onrechtmatige handeling die een ambtenaar als bedoeld in art. 8:2 lid 1 onder a raakt. -/
  | handelingJegensAmbtenaar
  /-- Elke andere handeling, zoals een feitelijke handeling of een onjuiste inlichting. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 8:88: valt deze schade onder de titel? Niet als tegen het besluit geen beroep openstaat (lid 2). -/
@[artikel "8:88" 1, artikel "8:88" 2]
def art8_88_vanToepassing (o : Schadeoorzaak) (belanghebbende besluitVanBeroepUitgezonderd : Bool) : Bool :=
  belanghebbende && o != .overig && !besluitVanBeroepUitgezonderd

/-- De feiten die de verdeling met de burgerlijke rechter bepalen (art. 8:89). -/
@[artikel "8:89"]
structure Schadeverzoek where
  /-- Lid 1: de rechter die in enige of hoogste aanleg over het besluit oordeelt. -/
  hoogsteRechter : Bestuursrechter
  /-- Lid 2: de gevraagde vergoeding, met de rente tot aan de dag van het verzoek. -/
  gevraagd : Nat
  /-- Lid 3: de belanghebbende was over deze schade al bij de burgerlijke rechter begonnen. -/
  eerderBurgerlijkeRechter : Bool := false
  deriving DecidableEq, Repr

/-- Hoe de bevoegdheid is verdeeld. -/
@[artikel "8:89"]
inductive Schaderechter where
  /-- Lid 1: alleen de bestuursrechter. -/
  | alleenBestuursrechter
  /-- Lid 2: de belanghebbende kan kiezen. -/
  | keuze
  /-- Lid 2 en 3: alleen de burgerlijke rechter. -/
  | alleenBurgerlijkeRechter
  deriving DecidableEq, Repr

/-- Art. 8:89 lid 1–3: bij de Centrale Raad van Beroep en de Hoge Raad is de bestuursrechter exclusief bevoegd. Anders
tot en met € 25.000, en niet meer als de belanghebbende al naar de burgerlijke rechter was gegaan. -/
@[artikel "8:89" 1, artikel "8:89" 2, artikel "8:89" 3]
def Schadeverzoek.rechter (s : Schadeverzoek) : Schaderechter :=
  if s.hoogsteRechter == .centraleRaadVanBeroep || s.hoogsteRechter == .hogeRaad then .alleenBestuursrechter
  else if s.gevraagd ≤ 25000 && !s.eerderBurgerlijkeRechter then .keuze
  else .alleenBurgerlijkeRechter

/-- € 25.000 kan nog bij de bestuursrechter, een euro meer niet. In het sociale zekerheidsrecht is er geen grens. -/
example :
    (Schadeverzoek.rechter { hoogsteRechter := .afdelingBestuursrechtspraak, gevraagd := 25000 }) = .keuze ∧
    (Schadeverzoek.rechter { hoogsteRechter := .afdelingBestuursrechtspraak, gevraagd := 25001 }) =
      .alleenBurgerlijkeRechter ∧
    (Schadeverzoek.rechter { hoogsteRechter := .centraleRaadVanBeroep, gevraagd := 1000000 }) =
      .alleenBestuursrechter := by decide

/-- Art. 8:89 lid 4: zolang het verzoek bij de bestuursrechter loopt, verklaart de burgerlijke rechter een vordering
over dezelfde schade niet-ontvankelijk. -/
@[artikel "8:89" 4]
def art8_89_lid4_burgerlijkeRechterNietOntvankelijk (verzoekAanhangig zelfdeSchade : Bool) : Bool :=
  verzoekAanhangig && zelfdeSchade

/-! ## Het verzoek (art. 8:90–8:92) -/

/-- Wanneer het verzoek is gedaan (art. 8:90 lid 2 en 8:91). -/
@[artikel "8:90", artikel "8:91"]
inductive Verzoekmoment where
  /-- Los van een beroep. `eerstGevraagd`: de dag waarop het bestuursorgaan schriftelijk om vergoeding is gevraagd.
  `nietTeVergen`: dat kon redelijkerwijs niet van hem worden gevergd. -/
  | zelfstandig (eerstGevraagd : Option Dag) (nietTeVergen : Bool)
  /-- Tijdens het beroep tegen het schadeveroorzakende besluit. -/
  | tijdensBeroep
  /-- Tijdens het hoger beroep. -/
  | tijdensHogerBeroep
  deriving DecidableEq, Repr

/-- Art. 8:90 lid 2 en 8:91 lid 2: is het verzoek niet te vroeg? Een zelfstandig verzoek kan pas acht weken nadat het
bestuursorgaan om vergoeding is gevraagd; tijdens een beroep geldt die eis niet. -/
@[artikel "8:90" 2, artikel "8:91" 2]
def Verzoekmoment.nietTeVroeg (ingediend : Dag) : Verzoekmoment → Bool
  | .zelfstandig eerst nietTeVergen => nietTeVergen || eerst.any fun d => decide (d + weken 8 ≤ ingediend)
  | .tijdensBeroep | .tijdensHogerBeroep => true

/-- Bij welke rechter het verzoek hoort. -/
@[artikel "8:90" 1, artikel "8:91" 1]
inductive Schadeforum where
  /-- Art. 8:90 lid 1: de rechter die bevoegd is in beroep tegen het besluit. -/
  | beroepsrechterInEersteAanleg
  /-- Art. 8:91 lid 1: de rechter waar het beroep of hoger beroep loopt. -/
  | rechterWaarZaakLoopt
  deriving DecidableEq, Repr

/-- Art. 8:90 lid 1 en 8:91 lid 1. -/
@[artikel "8:90" 1, artikel "8:91" 1]
def Verzoekmoment.forum : Verzoekmoment → Schadeforum
  | .zelfstandig _ _ => .beroepsrechterInEersteAanleg
  | .tijdensBeroep | .tijdensHogerBeroep => .rechterWaarZaakLoopt

/-- Art. 8:91 lid 3: de hogerberoepsrechter beslist zelf, tenzij het verzoek naar zijn oordeel behandeling door de
rechtbank behoeft. -/
@[artikel "8:91" 3]
def art8_91_lid3_beslist (behandelingDoorRechtbankNodig : Bool) (hogerberoepsrechter : Bestuursrechter) :
    Bestuursrechter := if behandelingDoorRechtbankNodig then .rechtbank else hogerberoepsrechter

/-- Het verzoekschrift (art. 8:92). -/
@[artikel "8:92"]
structure Schadeverzoekschrift where
  ondertekend : Bool
  naamEnAdres : Bool             -- a
  dagtekening : Bool             -- b
  oorzaak : Bool                 -- c
  aardVanDeSchade : Bool         -- d
  /-- d: het bedrag met specificatie was redelijkerwijs te geven, en is gegeven. -/
  bedragMogelijk : Bool
  bedrag : Bool
  gronden : Bool                 -- e
  /-- Lid 2: afschriften van het besluit en van het eerdere verzoek zijn mogelijk, en zijn overgelegd. -/
  afschriftenMogelijk : Bool := false
  afschriften : Bool := false
  /-- Lid 3 met art. 6:5 lid 3: een noodzakelijke vertaling. -/
  vertalingNodig : Bool := false
  vertaling : Bool := false
  deriving DecidableEq, Repr

@[artikel "8:92" 1, artikel "8:92" 2, artikel "8:92" 3]
def Schadeverzoekschrift.voldoet (s : Schadeverzoekschrift) : Bool :=
  s.ondertekend && s.naamEnAdres && s.dagtekening && s.oorzaak && s.aardVanDeSchade && s.gronden &&
    (!s.bedragMogelijk || s.bedrag) && (!s.afschriftenMogelijk || s.afschriften) && (!s.vertalingNodig || s.vertaling)

/-! ## Verjaring, behandeling en uitspraak (art. 8:93–8:95) -/

/-- De dagen die de verjaring van art. 8:93 bepalen. -/
@[artikel "8:93"]
structure Schadeverjaring where
  /-- De benadeelde werd bekend met de schade en de aansprakelijke (art. 3:310 lid 1 BW). -/
  bekend : Dag
  /-- a: de dag waarop de vernietiging onherroepelijk werd. -/
  vernietigingOnherroepelijk : Option Dag := none
  /-- b: de dag waarop het bestuursorgaan de onrechtmatigheid erkende. -/
  erkend : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 8:93: de dag waarna de termijn loopt, of `none` zolang het besluit niet is vernietigd en de onrechtmatigheid
niet is erkend. Van a en b telt de eerste; "of" laat ook toe dat de laatste telt. -/
@[artikel "8:93"]
def Schadeverjaring.beginpunt (s : Schadeverjaring) : Option Dag :=
  match s.vernietigingOnherroepelijk, s.erkend with
  | some a, some b => some (max s.bekend (min a b))
  | some a, none | none, some a => some (max s.bekend a)
  | none, none => none

/-- Art. 8:93 met art. 3:310 lid 1 BW: de laatste dag waarop het verzoek niet is verjaard. Art. 8:93 stelt het begin van de vijf jaar uit. Leeskeuze: ook de twintig jaar na het schadeveroorzakende besluit wachten op de vernietiging, want het artikel spreekt zonder onderscheid van "De verjaringstermijn";
andere lezing: dat geldt alleen voor de vijf jaar. `gebeurtenis`: de dag van het besluit. -/
@[artikel "8:93"]
def Schadeverjaring.laatsteDag (s : Schadeverjaring) (gebeurtenis : Dag) : Option Dag := s.beginpunt.bind fun b => (BurgerlijkWetboek.Vordering.schade (some b) (max gebeurtenis b)).laatsteDag

/-- Zolang het besluit niet is vernietigd en de fout niet is erkend, verjaart de vordering niet. -/
theorem Schadeverjaring.nietVoorVernietiging (b : Dag) : Schadeverjaring.beginpunt { bekend := b } = none := rfl

/-- Art. 8:94 lid 1: de groepen bepalingen die overeenkomstig gelden. -/
@[artikel "8:94" 1]
def art8_94_bepalingen : List String :=
  ["6:6", "6:14", "6:15", "6:17", "6:21", "6:24", "8:8–8:28", "8:29–8:51", "8:52–8:55", "8:56–8:69", "8:71",
    "8:74–8:80",
    "8:81–8:87"]

/-- Bepalingen die art. 8:94 lid 1 overslaat. -/
@[artikel "8:94" 1]
inductive Overgeslagen where
  | zwijgrecht            -- art. 8:28a
  | bestuurlijkeLus       -- art. 8:51a–8:51d
  | nietTijdig            -- art. 8:55b–8:55f
  | relativiteit          -- art. 8:69a
  | soortenUitspraken     -- art. 8:70
  | vernietiging          -- art. 8:72 en 8:72a
  | tussenuitspraak       -- art. 8:80a en 8:80b
  deriving DecidableEq, Repr

/-- Art. 8:94 lid 1, slot: bij belastingbesluiten geldt ook hoofdstuk V van de Algemene wet inzake rijksbelastingen. -/
@[artikel "8:94" 1]
def art8_94_awrGeldt (besluitArt26Awr : Bool) : Bool := besluitArt26Awr

vereist AlgemeneWetInzakeRijksbelastingen art "26" voor art8_94_awrGeldt omdat "welke besluiten"

/-- Art. 8:94 lid 2: voor een verzoek tijdens beroep of hoger beroep is geen (extra) griffierecht verschuldigd. -/
@[artikel "8:94" 2]
def Verzoekmoment.griffierechtVerschuldigd : Verzoekmoment → Bool
  | .zelfstandig _ _ => true
  | .tijdensBeroep | .tijdensHogerBeroep => false

/-- Art. 8:95: wat het bestuursorgaan moet betalen: het toegewezen bedrag, nooit meer dan gevraagd. -/
@[artikel "8:95"]
def art8_95_veroordeling (gevraagd toewijsbaar : Nat) : Nat := min gevraagd toewijsbaar

end Wetgeving.Awb

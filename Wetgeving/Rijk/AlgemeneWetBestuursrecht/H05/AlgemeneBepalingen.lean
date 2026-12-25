import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Deelneming
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Herstelsancties

/-!
# Awb, titel 5.1 (art. 5:1–5:10a): algemene bepalingen over bestuurlijke sancties

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Art. 5:1 lid 1 en 2 en de sanctiesoorten van art. 5:2 lid 1 staan in `Herstelsancties.lean`.
-/

namespace Wetgeving.Awb

/-- Art. 5:1 lid 3: wie een overtreding kan begaan. -/
@[artikel "5:1" 3]
inductive Art5_1_Persoon where
  | natuurlijkePersoon
  | rechtspersoon
  /-- Opdrachtgever tot de overtreding van een rechtspersoon, of feitelijk leidinggevende: art. 51 lid 2 Sr. -/
  | opdrachtgeverOfFeitelijkLeidinggevende
  /-- Gelijkgesteld met een rechtspersoon: art. 51 lid 3 Sr, zoals de maatschap. -/
  | gelijkgesteld
  deriving DecidableEq, Repr

/-- Art. 5:1 lid 3 verklaart art. 51 lid 2 en 3 Sr van overeenkomstige toepassing: als wie van de vervolgden daar deze
persoon telt. -/
@[artikel "5:1" 3]
def Art5_1_Persoon.volgensArt51 (opdrachtgever : Bool) : Art5_1_Persoon → WetboekVanStrafrecht.Vervolgde
  | .natuurlijkePersoon => .anderNatuurlijkPersoon
  | .rechtspersoon | .gelijkgesteld => .rechtspersoon
  | .opdrachtgeverOfFeitelijkLeidinggevende => if opdrachtgever then .opdrachtgever else .feitelijkLeidinggever

/-- Art. 5:1 lid 3: tegen deze persoon kan een sanctie worden opgelegd. Wie alleen opdracht gaf of leiding gaf, kan
alleen worden aangesproken als de rechtspersoon zelf een overtreding beging. -/
@[artikel "5:1" 3]
def art5_1_lid3_aansprakelijk (pleegtOfMedepleegt overtredingDoorRechtspersoon : Bool) : Art5_1_Persoon → Bool
  | .opdrachtgeverOfFeitelijkLeidinggevende => overtredingDoorRechtspersoon
  | _ => pleegtOfMedepleegt

/-- Voor wie opdracht of leiding gaf, komt art. 5:1 lid 3 overeen met art. 51 Sr. -/
theorem art5_1_lid3_alsArt51 (p o r : Bool) :
    art5_1_lid3_aansprakelijk p r .opdrachtgeverOfFeitelijkLeidinggevende =
      WetboekVanStrafrecht.art51_vervolgbaar r (Art5_1_Persoon.opdrachtgeverOfFeitelijkLeidinggevende.volgensArt51 o) := by
  cases r <;> cases o <;> rfl

/-- Wat een maatregel beoogt (art. 5:2 lid 1). -/
@[artikel "5:2" 1]
inductive Art5_2_Strekking where
  /-- b: ongedaan maken, beëindigen, herhaling voorkomen, of gevolgen wegnemen of beperken. -/
  | herstel
  /-- c: leed toevoegen. -/
  | leedtoevoeging
  deriving DecidableEq, Repr

/-- Een maatregel van een bestuursorgaan na een overtreding (art. 5:2). -/
@[artikel "5:2"]
structure Art5_2_Maatregel where
  doorBestuursorgaan : Bool
  wegensOvertreding : Bool
  /-- Lid 1 onder a: een opgelegde verplichting of onthouden aanspraak. -/
  verplichtingOfOnthoudenAanspraak : Bool
  /-- Lid 2: de enkele last tot het verrichten van bepaalde handelingen, zonder gevolg bij niet-naleving. -/
  enkeleLast : Bool := false
  strekking : Art5_2_Strekking
  deriving DecidableEq, Repr

/-- Art. 5:2 lid 1 en 2: welke bestuurlijke sanctie dit is, of `none` als het er geen is. -/
@[artikel "5:2" 1, artikel "5:2" 2]
def art5_2_sanctie (m : Art5_2_Maatregel) : Option Sanctiesoort :=
  if m.doorBestuursorgaan && m.wegensOvertreding && m.verplichtingOfOnthoudenAanspraak && !m.enkeleLast then
    some (match m.strekking with | .herstel => .herstelsanctie | .leedtoevoeging => .bestraffendeSanctie)
  else none

/-- Een waarschuwing met alleen de opdracht om iets te doen, is geen bestuurlijke sanctie. -/
theorem art5_2_lid2_enkeleLast (m : Art5_2_Maatregel) (h : m.enkeleLast = true) : art5_2_sanctie m = none := by
  simp [art5_2_sanctie, h]

/-- Art. 5:3: voor welke sancties art. 5:4–5:10 gelden: die van hoofdstuk 5 zelf en andere die een wettelijk voorschrift
aanwijst. Art. 5:10a staat hier niet bij; dat artikel bepaalt zelf dat het voor bestraffende sancties geldt. -/
@[artikel "5:3"]
def art5_3_titelGeldt (geregeldInHoofdstuk5 aangewezenBijVoorschrift : Bool) : Bool :=
  geregeldInHoofdstuk5 || aangewezenBijVoorschrift

/-- De feiten voor het opleggen van een sanctie (art. 5:4–5:7). -/
@[artikel "5:4", artikel "5:5", artikel "5:6", artikel "5:7"]
structure Sanctiefeiten where
  /-- Art. 5:4 lid 1: bij of krachtens de wet verleende bevoegdheid. -/
  bevoegdheidBijWet : Bool
  /-- Art. 5:4 lid 2: overtreding en sanctie waren vóór de gedraging in een voorschrift omschreven. -/
  voorafOmschreven : Bool
  /-- De overtreding is begaan. -/
  overtreding : Bool
  /-- Art. 5:7: het gevaar voor de overtreding dreigt klaarblijkelijk (oordeel). -/
  dreigtKlaarblijkelijk : Bool := false
  /-- Art. 5:5: er is een rechtvaardigingsgrond, zoals overmacht of noodweer. -/
  rechtvaardigingsgrond : Bool := false
  /-- Art. 5:6: een andere herstelsanctie voor dezelfde overtreding is van kracht. -/
  andereHerstelsanctieVanKracht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:4–5:7: de sanctie mag worden opgelegd. Preventief (art. 5:7) en exclusief (art. 5:6) optreden gaat alleen
over herstelsancties; een boete kan er dus naast. -/
@[artikel "5:4" 1, artikel "5:4" 2, artikel "5:5", artikel "5:6", artikel "5:7"]
def art5_4_7_magOpleggen (s : Sanctiesoort) (f : Sanctiefeiten) : Bool :=
  f.bevoegdheidBijWet && f.voorafOmschreven && !f.rechtvaardigingsgrond &&
    match s with
    | .herstelsanctie => (f.overtreding || f.dreigtKlaarblijkelijk) && !f.andereHerstelsanctieVanKracht
    | .bestraffendeSanctie => f.overtreding

/-- Zolang een last onder dwangsom loopt, kan voor dezelfde overtreding geen last onder bestuursdwang worden opgelegd,
wel een boete. -/
example :
    let f : Sanctiefeiten :=
      { bevoegdheidBijWet := true, voorafOmschreven := true, overtreding := true
        andereHerstelsanctieVanKracht := true }
    art5_4_7_magOpleggen .herstelsanctie f = false ∧ art5_4_7_magOpleggen .bestraffendeSanctie f = true := by decide

/-- Voor een overtreding die alleen dreigt, is een boete niet mogelijk. -/
theorem art5_7_geenBoeteVooraf (f : Sanctiefeiten) (h : f.overtreding = false) :
    art5_4_7_magOpleggen .bestraffendeSanctie f = false := by simp [art5_4_7_magOpleggen, h]

/-- Art. 5:8: voor elk overtreden voorschrift kan een eigen sanctie volgen. Geeft de voorschriften waarvoor dat kan. -/
@[artikel "5:8"]
def art5_8_sancties {Voorschrift : Type} (overtreden : List Voorschrift) (mag : Voorschrift → Bool) :
    List Voorschrift :=
  overtreden.filter mag

/-- De beschikking die de sanctie oplegt (art. 5:9). -/
@[artikel "5:9"]
structure Art5_9_Vermelding where
  /-- a -/
  overtreding : Bool
  /-- a -/
  voorschrift : Bool
  /-- b -/
  plaatsEnTijdstip : Bool
  /-- b: de aanduiding van plaats en tijdstip is nodig. -/
  plaatsEnTijdstipNodig : Bool := true
  deriving DecidableEq, Repr

@[artikel "5:9"]
def Art5_9_Vermelding.volledig (v : Art5_9_Vermelding) : Bool :=
  v.overtreding && v.voorschrift && (v.plaatsEnTijdstip || !v.plaatsEnTijdstipNodig)

/-- Art. 5:10 lid 1: wie het geld krijgt: het bestuursorgaan dat de sanctie oplegde, tenzij een wettelijk voorschrift
anders bepaalt. -/
@[artikel "5:10" 1]
def art5_10_lid1_ontvanger {Orgaan : Type} (oplegger : Orgaan) (bijVoorschrift : Option Orgaan) : Orgaan :=
  bijVoorschrift.getD oplegger

/-- Art. 5:10 lid 2: de geldsom kan bij dwangbevel worden ingevorderd. Dit is de wettelijke grondslag die art. 4:115
eist; de overige voorwaarden staan in `H04/Dwangbevel.lean`. -/
@[artikel "5:10" 2]
def art5_10_lid2_dwangbevel (sanctieVerplichtTotBetaling : Bool) : Bool := sanctieVerplichtTotBetaling

/-- Een verhoor (art. 5:10a). -/
@[artikel "5:10a"]
structure Art5_10a_Verhoor where
  /-- Lid 1: met het oog op een bestraffende sanctie voor de verhoorde zelf. -/
  oogOpBestraffendeSanctie : Bool
  /-- Lid 2: vooraf is meegedeeld dat hij niet hoeft te antwoorden. -/
  cautieGegeven : Bool
  deriving DecidableEq, Repr

/-- Art. 5:10a lid 1: de verhoorde hoeft niet te antwoorden over de overtreding. Dat gaat voor op de medewerkingsplicht
van art. 5:20. -/
@[artikel "5:10a" 1]
def art5_10a_lid1_zwijgrecht (v : Art5_10a_Verhoor) : Bool := v.oogOpBestraffendeSanctie

@[artikel "5:10a" 2]
def art5_10a_lid2_cautieInOrde (v : Art5_10a_Verhoor) : Bool := !v.oogOpBestraffendeSanctie || v.cautieGegeven

end Wetgeving.Awb

import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen

/-!
# Burgerlijk Wetboek Boek 3, titel 1, afdeling 1A en 1B: elektronisch verkeer en administratie (art. 3:15a–3:15j)

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

Art. 3:15b is vervallen; art. 3:15c staat bij `Schakelbepaling` in `Goederen.lean`. De administratieplicht van een rechtspersoon (art. 2:10) staat in `Boek2/Administratie.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De elektronische handtekening (art. 3:15a) -/

/-- De drie soorten uit art. 3 van de eIDAS-verordening. -/
@[artikel "3:15a"]
inductive ElektronischeHandtekening where
  /-- Onderdeel 12. -/
  | gekwalificeerd
  /-- Onderdeel 11. -/
  | geavanceerd
  /-- Onderdeel 10. -/
  | gewoon
  deriving DecidableEq, Repr

vereist VerordeningEIDAS art "3" voor ElektronischeHandtekening omdat "art. 3:15a: de drie soorten handtekening"

/-- Art. 3:15a: heeft de handtekening dezelfde rechtsgevolgen als een handgeschreven? Een gekwalificeerde altijd; de andere twee als de methode voldoende betrouwbaar is voor het doel en de omstandigheden. -/
@[artikel "3:15a"]
def art3_15a_alsHandgeschreven (h : ElektronischeHandtekening) (methodeVoldoendeBetrouwbaar : Bool) : Bool := h == .gekwalificeerd || methodeVoldoendeBetrouwbaar

/-- **Geavanceerd geeft in deze bepaling geen voorsprong op gewoon**: beide staan of vallen met dezelfde toets. -/
theorem art3_15a_geavanceerd (b : Bool) : art3_15a_alsHandgeschreven .geavanceerd b = art3_15a_alsHandgeschreven .gewoon b := rfl

/-! ## Diensten van de informatiemaatschappij (art. 3:15d–3:15f) -/

/-- Art. 3:15d lid 3: een dienst van de informatiemaatschappij. -/
@[artikel "3:15d" 3]
structure Dienst where
  gewoonlijkTegenVergoeding : Bool
  geheelElektronisch : Bool
  /-- Op afstand: partijen zijn niet tegelijk op dezelfde plaats. -/
  opAfstand : Bool
  opIndividueelVerzoek : Bool
  deriving DecidableEq, Repr

@[artikel "3:15d" 3]
def Dienst.informatiemaatschappij (d : Dienst) : Bool := d.gewoonlijkTegenVergoeding && d.geheelElektronisch && d.opAfstand && d.opIndividueelVerzoek

/-- Een radio-uitzending is geen dienst van de informatiemaatschappij: niemand vraagt haar individueel aan. -/
example : Dienst.informatiemaatschappij ⟨true, true, true, false⟩ = false := rfl

/-- Wat de dienstverlener over zichzelf bekendmaakt (art. 3:15d lid 1). -/
@[artikel "3:15d" 1]
inductive Dienstgegeven where
  /-- a en b. -/
  | identiteitEnAdres | snelContactMetEmail
  /-- c. -/
  | registerinschrijving
  /-- d. -/
  | toezichthouder
  /-- e. -/
  | beroepsgegevens
  /-- f. -/
  | btwNummer
  deriving DecidableEq, Repr

/-- Welke omstandigheden een gegeven verplicht maken. -/
@[artikel "3:15d" 1]
structure Dienstverlener where
  ingeschrevenInRegister : Bool := false
  vergunningplichtig : Bool := false
  gereglementeerdBeroep : Bool := false
  btwPlichtig : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:15d" 1]
def Dienstgegeven.verplicht (v : Dienstverlener) : Dienstgegeven → Bool
  | .identiteitEnAdres | .snelContactMetEmail => true
  | .registerinschrijving => v.ingeschrevenInRegister
  | .toezichthouder => v.vergunningplichtig
  | .beroepsgegevens => v.gereglementeerdBeroep
  | .btwNummer => v.btwPlichtig

/-- Art. 3:15d lid 1 en 2: alle verplichte gegevens staan er, gemakkelijk, rechtstreeks en permanent toegankelijk, en prijzen zijn duidelijk met de vermelding of belasting en leveringskosten erin zitten. -/
@[artikel "3:15d" 1, artikel "3:15d" 2]
def art3_15d_voldaan (v : Dienstverlener) (getoond : List Dienstgegeven) (toegankelijk noemtPrijzen prijsDuidelijkMetBelastingEnKosten : Bool) : Bool :=
  [Dienstgegeven.identiteitEnAdres, .snelContactMetEmail, .registerinschrijving, .toezichthouder, .beroepsgegevens, .btwNummer].all
    (fun g => !g.verplicht v || getoond.contains g) && toegankelijk && (!noemtPrijzen || prijsDuidelijkMetBelastingEnKosten)

/-- **Een adres is ook voor een webwinkel zonder kantoor verplicht**: een contactformulier alleen voldoet nooit. -/
theorem art3_15d_alleenContact (v : Dienstverlener) (a b c : Bool) : art3_15d_voldaan v [.snelContactMetEmail] a b c = false := by
  simp [art3_15d_voldaan, Dienstgegeven.verplicht]

vereist WetOpDeOmzetbelasting1968 art "2a" lid 1 voor Dienstverlener omdat "art. 3:15d lid 1 onder f: het btw-identificatienummer"

/-- Reclame binnen een dienst van de informatiemaatschappij (art. 3:15e). Lid 2 is vervallen. -/
@[artikel "3:15e" 1]
structure Reclame where
  /-- a -/
  herkenbaar : Bool
  /-- b -/
  noemtOpdrachtgever : Bool
  /-- c: een aanbieding, wedstrijd of spel, en of de aard en voorwaarden duidelijk zijn. -/
  aanbiedingOfSpel : Bool := false
  voorwaardenDuidelijk : Bool := false
  /-- d: ongevraagde e-mail, en of die al bij ontvangst herkenbaar is. -/
  ongevraagdeMail : Bool := false
  herkenbaarBijOntvangst : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:15e" 1]
def art3_15e_voldaan (r : Reclame) : Bool :=
  r.herkenbaar && r.noemtOpdrachtgever && (!r.aanbiedingOfSpel || r.voorwaardenDuidelijk) && (!r.ongevraagdeMail || r.herkenbaarBijOntvangst)

/-- Art. 3:15e lid 3: commerciële communicatie prijst goederen, diensten of het imago aan van wie een activiteit of gereglementeerd beroep uitoefent. Een domeinnaam of e-mailadres is het niet, en een onafhankelijke
mededeling, vooral zonder betaling, ook niet. -/
@[artikel "3:15e" 3]
def art3_15e_commercieel (prijstAan alleenToegangsinformatie onafhankelijkOpgesteld : Bool) : Bool := prijstAan && !alleenToegangsinformatie && !onafhankelijkOpgesteld

/-- Art. 3:15f: waarvoor afnemers en dienstverleners bij de aangewezen rechtspersoon terechtkunnen (lid 1); hij werkt samen met die in andere EER-staten (lid 2). -/
@[artikel "3:15f" 1, artikel "3:15f" 2]
inductive Informatiepunt where
  /-- a -/
  | rechtenKlachtenEnRechtsmiddelen
  /-- b -/
  | waarHulpTeVinden
  deriving DecidableEq, Repr

/-- Art. 3:15f lid 3: controleurs van de FIOD-ECD sporen overtredingen op van art. 3:15d en van art. 3:15e lid 1. De straf staat in de Wet op de economische delicten. -/
@[artikel "3:15f" 3]
def art3_15f_opsporing (dienstVoldoet reclameVoldoet : Bool) : Bool := !(dienstVoldoet && reclameVoldoet)

/-! ## Administratie (art. 3:15i en 3:15j) -/

/-- Art. 3:15i lid 1: de administratie is zo gevoerd en bewaard dat rechten en verplichtingen te allen tijde kenbaar zijn. De plicht geldt voor wie een bedrijf of zelfstandig een beroep uitoefent. Lid 2 verklaart art. 2:10 lid 2–4 van
overeenkomstige toepassing: jaarlijks een balans en staat van baten en lasten, zeven jaar bewaren, en overbrengen op een andere gegevensdrager (`art2_10_bewaarjaren`). -/
@[artikel "3:15i" 1, artikel "3:15i" 2]
def art3_15i_nageleefd (bedrijfOfZelfstandigBeroep rechtenEnPlichtenKenbaar balansBinnenZesMaanden bewaard : Bool) : Bool :=
  !bedrijfOfZelfstandigBeroep || (rechtenEnPlichtenKenbaar && balansBinnenZesMaanden && bewaard)

/-- Wie openlegging kan vorderen (art. 3:15j). -/
@[artikel "3:15j"]
inductive Openleggingseiser where
  /-- a: boekhouding van de erflater. -/
  | erfgenaam
  /-- b: boekhouding over de gemeenschap. -/
  | deelgenoot
  /-- c: boekhouding van de vennootschap. -/
  | vennoot
  /-- d: alleen bij faillissement of schuldsanering. -/
  | schuldeiser (faillissementOfSanering : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:15j: openlegging, voor zover de eiser een rechtstreeks en voldoende belang heeft. -/
@[artikel "3:15j"]
def Openleggingseiser.kanVorderen (e : Openleggingseiser) (rechtstreeksEnVoldoendeBelang : Bool) : Bool := rechtstreeksEnVoldoendeBelang && match e with
  | .erfgenaam | .deelgenoot | .vennoot => true
  | .schuldeiser f => f
  | .ander => false

/-- **Een schuldeiser krijgt de boeken pas te zien als het te laat is**: bij een slecht betalende schuldenaar die nog niet failliet is, geeft dit artikel hem niets. (Art. 843a Rv geeft een eigen weg naar bescheiden.) -/
theorem art3_15j_schuldeiser (b : Bool) : (Openleggingseiser.schuldeiser false).kanVorderen b = false := by cases b <;> rfl

end Wetgeving.BurgerlijkWetboek

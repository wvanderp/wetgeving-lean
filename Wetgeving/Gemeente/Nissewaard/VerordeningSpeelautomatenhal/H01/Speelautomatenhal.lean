import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.WetOpDeKansspelen.Titel5a.Speelautomaten

/-!
# Verordening speelautomatenhal (CVDR398791/1)

Verordening van de raad van Spijkenisse van 23 april 2014, bij besluit van 2 januari 2015 voor
heel Nissewaard geldend verklaard (art. 29 lid 1 Wet algemene regels herindeling; Gemeenteblad
2015, 10536). Geldt sinds 13 februari 2015, ook op 9 februari 2024. Grondslag: art. 30c lid 1
onder b Wet op de kansspelen. Beleidsregels: CVDR398811/1.
-/

namespace Wetgeving.VerordeningSpeelautomatenhal

/-- Inwerkingtreding na de geldendverklaring, zonder einddatum. -/
def looptijd : Looptijd := ⟨⟨2015, 2, 13⟩, none⟩

/-- De feiten over het houden van een speelautomatenhal op een dag. -/
structure Hal where
  op : Datum
  /-- De inrichting is een speelautomatenhal in de zin van art. 30c lid 1 onder b Wok. De
  verordening omschrijft het begrip zelf niet. -/
  speelautomatenhal : Bool
  /-- De ondernemer heeft een speelautomatenhalvergunning. -/
  vergunning : Bool := false
  /-- Voortzetting na wisseling van ondernemer die art. 11 lid 2 toestaat. -/
  voortzettingArt11 : Bool := false
  /-- De hal is voor het publiek geopend. -/
  geopend : Bool := false
  /-- De beheerder die op de vergunning staat, is aanwezig. -/
  beheerderAanwezig : Bool := false
  /-- Geboortedata van de bezoekers die zijn toegelaten. -/
  toegelaten : List Datum := []
  deriving DecidableEq, Repr

/-- Is de plaats een speelautomatenhal in de zin van art. 30c lid 1 onder b Wok? Levert het veld
`Hal.speelautomatenhal`. -/
def isSpeelautomatenhal : Wetgeving.WetOpDeKansspelen.Plaats → Bool
  | .speelautomatenhal _ => true
  | _ => false

/-- Koppelpunt voor APV 2:39 lid 2: voorziet de verordening in de situatie? Dat doet zij voor
elke speelautomatenhal, want art. 4 lid 1 stelt daarvoor een eigen vergunningplicht. -/
@[artikel "4"]
def art4_voorziet (h : Hal) : Bool := looptijd.geldtOp h.op && h.speelautomatenhal

/-- Art. 4 lid 1: een hal houden zonder vergunning van de burgemeester. -/
@[artikel "4" 1]
def art4_lid1_verboden (h : Hal) : Bool :=
  art4_voorziet h && !(h.vergunning || h.voortzettingArt11)

/-- Art. 4 lid 2: geopend zonder dat de vermelde beheerder aanwezig is. -/
@[artikel "4" 2]
def art4_lid2_verboden (h : Hal) : Bool := art4_voorziet h && h.geopend && !h.beheerderAanwezig

/-- Art. 4 lid 3: de toegangsleeftijd. -/
@[artikel "4" 3]
def art4_lid3_leeftijd : Nat := 21

/-- Art. 4 lid 3: iemand toelaten die nog geen 21 jaar is. -/
@[artikel "4" 3]
def art4_lid3_verboden (h : Hal) : Bool :=
  art4_voorziet h && h.toegelaten.any (fun g => !g.leeftijdBereikt h.op art4_lid3_leeftijd)

/-- Art. 6 lid 1 en 2: ten hoogste één vergunning van elke soort. -/
@[artikel "6"]
def art6_maximumVergunningen : Nat := 1

/-- Art. 6 lid 3: ten hoogste 230 kansspelautomaten. -/
@[artikel "6" 3]
def art6_lid3_aantalToegestaan (automaten : Nat) : Bool := decide (automaten ≤ 230)

/-- Een aanvraag om een speelautomatenhalvergunning. -/
structure Aanvraag where
  /-- Art. 2: tegelijk is een aanwezigheidsvergunning aangevraagd. -/
  aanwezigheidsvergunningAangevraagd : Bool
  /-- Art. 8 lid 1 onder a: aantal al verleende speelautomatenhalvergunningen. -/
  alVerleend : Nat
  /-- Onder b. -/
  strijdMetBestemmingsplan : Bool
  /-- Onder c: de eisen krachtens art. 30d lid 4 Wok. -/
  voldoetEisen30dLid4 : Bool
  /-- Lid 2 onder a. -/
  beheerder25 : Bool
  /-- Lid 2 onder b. -/
  kwaliteitUitstralingDifferentiatie : Bool
  /-- Lid 2 onder c. -/
  continuiteitAangetoond : Bool
  /-- Lid 2 onder d. -/
  bijdrageVerslavingspreventie : Bool
  /-- Lid 2 onder e. -/
  nadeligWoonEnLeefklimaat : Bool
  deriving DecidableEq, Repr

/-- Art. 2: zonder aanvraag om de aanwezigheidsvergunning wordt de aanvraag niet behandeld. -/
@[artikel "2"]
def art2_behandeld (a : Aanvraag) : Bool := a.aanwezigheidsvergunningAangevraagd

/-- Art. 8 lid 1: verplichte weigering. -/
@[artikel "8" 1]
def art8_lid1_moetWeigeren (a : Aanvraag) : Bool :=
  decide (art6_maximumVergunningen ≤ a.alVerleend) || a.strijdMetBestemmingsplan ||
    !a.voldoetEisen30dLid4

/-- Art. 8 lid 2: de burgemeester kan weigeren. -/
@[artikel "8" 2]
def art8_lid2_kanWeigeren (a : Aanvraag) : Bool :=
  !a.beheerder25 || !a.kwaliteitUitstralingDifferentiatie || !a.continuiteitAangetoond ||
    !a.bijdrageVerslavingspreventie || a.nadeligWoonEnLeefklimaat

/-- Art. 9 lid 1 en 2: de duur van de vergunningen in jaren; `none` is onbepaalde tijd. -/
@[artikel "9"]
def art9_duurSpeelautomatenhalvergunning : Option Nat := none
@[artikel "9"]
def art9_duurAanwezigheidsvergunning : Option Nat := some 10

/-- Art. 9 lid 10: geen positieve fictieve beschikking. -/
@[artikel "9" 10]
def art9_lid10_lexSilentioPositivo : Bool := false

/-- Art. 10 lid 4 en 5: laatste dag om te beslissen op een aanvraag wegens gewijzigde leiding.
Lid 5 verwijst naar "de in het derde lid genoemde termijn"; de termijn staat in lid 4. -/
@[artikel "10"]
def art10_beslistermijn (ontvangen : Dag) (verdaagd : Bool) : Dag :=
  ontvangen + weken 4 + if verdaagd then weken 4 else 0

/-- Art. 11: voortzetting na wisseling van ondernemer. De vergunning vervalt van rechtswege;
doorgaan mag zolang op een tijdige nieuwe aanvraag niet is beslist en er geen vrees voor ernstig
gevaar is. -/
@[artikel "11"]
def art11_voortzettingToegestaan (wijziging aanvraag : Dag) (beslist ernstigGevaar : Bool) : Bool :=
  decide (aanvraag ≤ wijziging + weken 4) && !beslist && !ernstigGevaar

/-- Art. 13: straf op overtreding van art. 4. -/
@[artikel "13"]
def art13_straf : WetboekVanStrafrecht.Strafbedreiging where
  hechtenis := some (.maanden 3)
  geldboete := .categorie .tweede

/-- De straf van art. 13 is precies het maximum van art. 154 Gemeentewet. -/
theorem art13_binnenGemeentewet154 :
    art13_straf = Gemeentewet.art154_lid1_maximum ∧
      Gemeentewet.art154_lid1_toegestaan art13_straf = true := by decide

/-- Is er al een hal vergund, dan moet elke volgende aanvraag worden geweigerd. -/
theorem art8_eenHal (a : Aanvraag) (h : 1 ≤ a.alVerleend) : art8_lid1_moetWeigeren a = true := by
  simp [art8_lid1_moetWeigeren, art6_maximumVergunningen, h]

/-- **Bevinding.** Ook zonder vergunning "voorziet" de verordening; APV 2:39 lid 1 geldt dan niet
en alleen art. 4 lid 1 van de verordening is overtreden. -/
theorem art4_zonderVergunningTochVoorzien :
    ∃ h : Hal, art4_voorziet h = true ∧ art4_lid1_verboden h = true :=
  ⟨{ op := peildatum, speelautomatenhal := true }, by decide, by decide⟩

/-- Op 9 februari 2024: een bezoeker van twintig jaar mag er niet in, iemand die die dag 21 wordt wel. -/
example : let h : Hal := { op := ⟨2024, 2, 9⟩, speelautomatenhal := true, vergunning := true }
    art4_lid3_verboden { h with toegelaten := [⟨2003, 2, 10⟩] } = true ∧
    art4_lid3_verboden { h with toegelaten := [⟨2003, 2, 9⟩] } = false := by decide

end Wetgeving.VerordeningSpeelautomatenhal

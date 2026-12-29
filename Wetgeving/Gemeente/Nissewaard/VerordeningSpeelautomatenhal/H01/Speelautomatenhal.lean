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

/-- Art. 6 lid 3: het hoogste aantal kansspelautomaten. -/
@[artikel "6" 3]
def art6_lid3_maximum : Nat := 230

/-- Art. 6 lid 3: ten hoogste 230 kansspelautomaten. -/
@[artikel "6" 3]
def art6_lid3_aantalToegestaan (automaten : Nat) : Bool := decide (automaten ≤ art6_lid3_maximum)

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
  /-- Art. 10 lid 1: een nieuwe aanvraag omdat de vermelde beheerder of bedrijfsleider dat niet meer is. -/
  gewijzigdeLeiding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2: zonder aanvraag om de aanwezigheidsvergunning wordt de aanvraag niet behandeld. Bij een aanvraag wegens
gewijzigde leiding geldt art. 2 niet (art. 10 lid 3): de aanwezigheidsvergunning blijft dan van kracht. -/
@[artikel "2"]
def art2_behandeld (a : Aanvraag) : Bool := a.gewijzigdeLeiding || a.aanwezigheidsvergunningAangevraagd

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

/-- **Bevinding.** Verliest de beheerder zijn functie, dan moet de ondernemer binnen vier weken een nieuwe
speelautomatenhalvergunning aanvragen (art. 10 lid 1). Zijn oude vergunning is dan nog verleend, dus art. 8 lid 1 onder a
schrijft weigering voor. Art. 10 lid 3 zet wel art. 2 en 3 opzij, maar art. 8 niet. -/
theorem art10_nieuweAanvraagMoetGeweigerd (a : Aanvraag) (hl : a.gewijzigdeLeiding = true) (hv : a.alVerleend = 1) :
    art2_behandeld a = true ∧ art8_lid1_moetWeigeren a = true :=
  ⟨by simp [art2_behandeld, hl], art8_eenHal a (by omega)⟩

/-- Art. 8 lid 2: elk van de vijf gronden is op zichzelf genoeg om te mogen weigeren, maar geen ervan verplicht daartoe. Zonder
zo'n grond mag weigeren op lid 2 niet. -/
theorem art8_lid2_elkeGrondApart :
    let goed : Aanvraag := ⟨true, 0, false, true, true, true, true, true, false, false⟩
    art8_lid2_kanWeigeren goed = false ∧
      [{ goed with beheerder25 := false }, { goed with kwaliteitUitstralingDifferentiatie := false },
        { goed with continuiteitAangetoond := false }, { goed with bijdrageVerslavingspreventie := false },
        { goed with nadeligWoonEnLeefklimaat := true }].all
          (fun a => art8_lid2_kanWeigeren a && !art8_lid1_moetWeigeren a) = true := by decide

/-- Art. 4 leden 2 en 3: een vergunning alleen is niet genoeg. Open zonder de vermelde beheerder is verboden, en een bezoeker mag pas
op zijn eenentwintigste verjaardag naar binnen, niet de dag ervoor. -/
theorem art4_vergunningIsNietGenoeg :
    let h : Hal := { op := voorbeelddag, speelautomatenhal := true, vergunning := true, geopend := true }
    art4_lid1_verboden h = false ∧ art4_lid2_verboden h = true ∧
      art4_lid2_verboden { h with beheerderAanwezig := true } = false ∧
      art4_lid3_verboden { h with toegelaten := [⟨2003, 2, 10⟩] } = true ∧
      art4_lid3_verboden { h with toegelaten := [⟨2003, 2, 9⟩] } = false := by decide

/-- Art. 11 met art. 4 lid 1: na een wisseling van ondernemer is de vergunning vervallen. Op dag 28 kan de nieuwe ondernemer nog
aanvragen en doorgaan; vraagt hij pas op dag 29 aan, dan overtreedt hij art. 4 lid 1. Na de beslissing, of bij vrees voor
ernstig gevaar, mag hij ook niet doorgaan. -/
theorem art11_teLaatAangevraagd (h : Hal) (wijziging : Dag) (hv : h.vergunning = false)
    (hh : art4_voorziet h = true) :
    art4_lid1_verboden { h with voortzettingArt11 := art11_voortzettingToegestaan wijziging (wijziging + 28) false false } =
        false ∧
      art4_lid1_verboden { h with voortzettingArt11 := art11_voortzettingToegestaan wijziging (wijziging + 29) false false } =
        true ∧
      art4_lid1_verboden { h with voortzettingArt11 := art11_voortzettingToegestaan wijziging wijziging true false } = true ∧
      art4_lid1_verboden { h with voortzettingArt11 := art11_voortzettingToegestaan wijziging wijziging false true } = true := by
  simp only [art4_voorziet] at hh
  simp [art4_lid1_verboden, art4_voorziet, art11_voortzettingToegestaan, hv, hh, weken]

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

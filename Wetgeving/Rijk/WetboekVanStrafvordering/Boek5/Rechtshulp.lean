import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Beklag

/-!
# Wetboek van Strafvordering, Boek 5, titel 1 en 2: internationale rechtshulp en onderzoeksteams (art. 5.1.1–5.2.5)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Wat een verdrag bepaalt, is invoer.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Titel 1: verzoeken om rechtshulp -/

/-- Soorten verzoek om rechtshulp (art. 5.1.1 lid 2). -/
@[artikel "5.1.1" 2]
inductive Rechtshulpsoort where
  | onderzoekshandeling
  | bepalingVoordeel
  | toezendingStukken
  | inlichtingen
  | betekening
  deriving DecidableEq, Repr

/-- Art. 5.1.1 lid 1, 3 en 4: de titel geldt voor zover andere wetten niets regelen; voor een internationaal gerecht alleen als een verdrag of ander
volkenrechtelijk instrument uitvoering meebrengt. -/
@[artikel "5.1.1" 1, artikel "5.1.1" 3, artikel "5.1.1" 4]
def art5_1_1_vanToepassing (andereWetRegelt vanInternationaalGerecht volgtUitVerdrag : Bool) : Bool :=
  !andereWetRegelt && (!vanInternationaalGerecht || volgtUitVerdrag)

/-- Wie in Nederland met rechtshulp te maken heeft. -/
inductive Rechtshulpautoriteit where
  | officier
  | rechterCommissaris
  | feitenrechter
  | opsporingsambtenaar
  | minister
  deriving DecidableEq, Repr

/-- Art. 5.1.2 lid 1 en 2: wie mag een verzoek aan het buitenland doen? Een opsporingsambtenaar alleen om inlichtingen van buitenlandse
opsporingsambtenaren, onder gezag van de officier. -/
@[artikel "5.1.2" 1, artikel "5.1.2" 2]
def Rechtshulpautoriteit.magVerzoeken (alleenPolitieinlichtingen : Bool) : Rechtshulpautoriteit → Bool
  | .officier | .rechterCommissaris | .feitenrechter => true
  | .opsporingsambtenaar => alleenPolitieinlichtingen
  | .minister => false

/-- Art. 5.1.2 lid 3: wie verzendt? De minister, tenzij een verdrag anders bepaalt; politie-inlichtingen ook een opsporingsambtenaar. -/
@[artikel "5.1.2" 3]
def art5_1_2_magVerzenden (verdragRechtstreeks alleenPolitieinlichtingen : Bool) : Rechtshulpautoriteit → Bool
  | .minister => true
  | .opsporingsambtenaar => alleenPolitieinlichtingen
  | _ => verdragRechtstreeks

/-- Art. 5.1.3: een bevoegdheid in het buitenland vragen mag alleen als zij in Nederland zou mogen. -/
@[artikel "5.1.3"]
def art5_1_3_toegestaan (inNederlandToegestaan voldoetWetPolitiegegevens : Bool) : Bool := inNederlandToegestaan && voldoetWetPolitiegegevens

/-- Wie per videoverbinding wordt gehoord (art. 5.1.3a en 5.1.9). -/
@[artikel "5.1.3a" 1, artikel "5.1.3a" 2, artikel "5.1.3a" 3, artikel "5.1.3a" 4, artikel "5.1.9" 1, artikel "5.1.9" 2, artikel "5.1.9" 3]
inductive Videogehoorde where
  | getuige
  | deskundige
  | verdachte
  deriving DecidableEq, Repr

/-- Art. 5.1.9: een buitenlands verzoek om videoverhoor voert de rechter-commissaris uit, op vordering van de officier; een getuige of deskundige onder
zijn leiding. -/
@[artikel "5.1.9" 1]
def Videogehoorde.onderLeidingRC : Videogehoorde → Bool
  | .getuige | .deskundige => true
  | .verdachte => false

/-! ### Weigeren of inwilligen (art. 5.1.4–5.1.6) -/

/-- Een buitenlands verzoek (art. 5.1.4 en 5.1.5). -/
@[artikel "5.1.4" 1, artikel "5.1.4" 2, artikel "5.1.4" 3, artikel "5.1.5" 1, artikel "5.1.5" 2, artikel "5.1.5" 3, artikel "5.1.5" 4, artikel "5.1.5" 5]
structure Rechtshulpverzoek where
  opVerdrag : Bool
  /-- Het verdrag verplicht tot inwilliging. -/
  verdragVerplicht : Bool := false
  strijdMetWet : Bool := false
  strijdAlgemeenBelang : Bool := false
  /-- Art. 5.1.5 lid 1 en 2. -/
  neBisInIdem : Bool := false
  /-- Lid 2: de verdachte wordt hier voor hetzelfde vervolgd en inwilliging schaadt die vervolging. -/
  schaadtNederlandseVervolging : Bool := false
  /-- Lid 3: gegrond vermoeden van flagrante schending van het EVRM. -/
  flagranteSchendingEVRM : Bool := false
  /-- Lid 4: vervolging om godsdienst, overtuiging, nationaliteit, ras of groep. -/
  discriminatoir : Bool := false
  /-- Lid 5 en 6: een politiek feit dat het verdrag niet uitzondert. -/
  politiekFeit : Bool := false
  /-- Lid 7: een fiscaal feit dat de Belastingdienst raakt, zonder afwijkend verdrag. -/
  fiscaalFeit : Bool := false
  /-- De machtiging van de minister van lid 5 of 7. -/
  machtigingMinister : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.1.5 lid 1–4: weigeringsgronden waar geen verdrag of machtiging tegen helpt. -/
@[artikel "5.1.5" 1, artikel "5.1.5" 2, artikel "5.1.5" 3, artikel "5.1.5" 4]
def Rechtshulpverzoek.geweigerd (v : Rechtshulpverzoek) : Bool :=
  v.neBisInIdem || v.schaadtNederlandseVervolging || v.flagranteSchendingEVRM || v.discriminatoir

/-- Art. 5.1.5 lid 5–7: is de machtiging van de minister geregeld? Voor een politiek feit kan zij alleen bij een verdrag. -/
@[artikel "5.1.5" 5, artikel "5.1.5" 6, artikel "5.1.5" 7]
def Rechtshulpverzoek.machtigingInOrde (v : Rechtshulpverzoek) : Bool :=
  (!v.politiekFeit || (v.machtigingMinister && v.opVerdrag)) && (!v.fiscaalFeit || v.machtigingMinister)

/-- **Art. 5.1.4 en 5.1.5: mag het verzoek worden ingewilligd?** Verplicht een verdrag, dan spelen eigen wet en algemeen belang geen rol meer. -/
@[artikel "5.1.4" 2, artikel "5.1.4" 3, artikel "5.1.5"]
def Rechtshulpverzoek.inwilligbaar (v : Rechtshulpverzoek) : Bool :=
  !v.geweigerd && v.machtigingInOrde && ((v.opVerdrag && v.verdragVerplicht) || (!v.strijdMetWet && !v.strijdAlgemeenBelang))

/-- **Zonder verdrag nooit rechtshulp voor een politiek feit**, ook niet met toestemming van de minister. -/
theorem art5_1_5_politiek (v : Rechtshulpverzoek) (h : v.politiekFeit = true) (g : v.opVerdrag = false) : v.inwilligbaar = false := by
  simp [Rechtshulpverzoek.inwilligbaar, Rechtshulpverzoek.machtigingInOrde, h, g]

/-- Art. 5.1.4 lid 4 en 5: de officier beslist zelf als het verdrag rechtstreekse toezending kent en geen machtiging van de minister nodig is; bij een
onvolledig verzoek krijgt de andere staat eerst de kans het aan te vullen. -/
@[artikel "5.1.4" 1, artikel "5.1.4" 4, artikel "5.1.4" 5]
def Rechtshulpverzoek.officierBeslistZelf (v : Rechtshulpverzoek) (rechtstreekseToezending : Bool) : Bool :=
  v.opVerdrag && rechtstreekseToezending && !v.politiekFeit && !v.fiscaalFeit && !v.discriminatoir

/-- Art. 5.1.6: spoedig, met terstond bericht, en zoveel mogelijk met de vormen die de andere staat vraagt. -/
@[artikel "5.1.6" 1, artikel "5.1.6" 2, artikel "5.1.6" 3]
def art5_1_6_vormVolgen (verdragStaatToe wetStaatToe : Bool) : Bool := verdragStaatToe && wetStaatToe

/-- Art. 5.1.7: inlichtingen zonder dwangmiddel of bijzondere bevoegdheid verstrekt een opsporingsambtenaar zelf, met aantekening in een register. -/
@[artikel "5.1.7" 1, artikel "5.1.7" 2, artikel "5.1.7" 3]
def art5_1_7_opsporingsambtenaar (alleenInlichtingen dwangmiddelNodig bijzondereBevoegdheidNodig : Bool) : Bool :=
  alleenInlichtingen && !dwangmiddelNodig && !bijzondereBevoegdheidNodig

/-- De toepassing van een bevoegdheid voor een ander land (art. 5.1.8). -/
@[artikel "5.1.8" 1, artikel "5.1.8" 3]
structure Rechtshulpbevoegdheid where
  opVerdrag : Bool
  /-- De eisen van dit wetboek afgezien van evenredigheid en onderzoeksbelang. -/
  wettelijkeEisen : Bool
  evenredigEnNodig : Bool
  /-- Toepassing alleen door of na machtiging van de rechter-commissaris. -/
  rechterVereist : Bool
  verzoekVanRechterlijkeAutoriteit : Bool
  deriving DecidableEq, Repr

/-- Art. 5.1.8 lid 1 en 3: mag de bevoegdheid worden toegepast? Bij een verdrag wordt niet getoetst aan evenredigheid en onderzoeksbelang. -/
@[artikel "5.1.8" 1, artikel "5.1.8" 3]
def Rechtshulpbevoegdheid.toegestaan (b : Rechtshulpbevoegdheid) : Bool :=
  b.wettelijkeEisen && (b.opVerdrag || b.evenredigEnNodig) && (!b.rechterVereist || b.verzoekVanRechterlijkeAutoriteit)

/-- **Voor een verdragsstaat mag de politie meer dan voor een Nederlandse zaak**: een onevenredige inzet blijft dan toegestaan. -/
theorem art5_1_8_onevenredig : (⟨true, true, false, false, false⟩ : Rechtshulpbevoegdheid).toegestaan = true ∧
    (⟨false, true, false, false, false⟩ : Rechtshulpbevoegdheid).toegestaan = false := by decide

/-- Art. 5.1.8 lid 2 en 4–6: de minst ingrijpende bevoegdheid, zo nodig via de rechter-commissaris, die de resultaten onverwijld aan de officier geeft; de
mededelingsplicht van art. 126bb geldt ook hier. -/
@[artikel "5.1.8" 2, artikel "5.1.8" 4, artikel "5.1.8" 5, artikel "5.1.8" 6]
def art5_1_8_keuze (ingrijpendheden : List Nat) (andereAangewezen : Option Nat) : Option Nat := andereAangewezen.or ingrijpendheden.min?

/-! ### Overdracht en beklag (art. 5.1.10 en 5.1.11) -/

/-- De resultaten die naar het buitenland moeten (art. 5.1.10). -/
@[artikel "5.1.10" 1, artikel "5.1.10" 3]
structure Overdracht where
  /-- De beslagene is op zijn beklagrecht gewezen; anders is dat om geheimhouding nagelaten. -/
  kennisGegeven : Option Dag
  beklagIngediend : Bool := false
  beklagOnherroepelijkBeslist : Bool := false
  /-- Beslag, of gegevens verkregen met een van de bevoegdheden van lid 3. -/
  onderVerlofplicht : Bool
  verlofRechtbank : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.1.11 lid 1: veertien dagen voor een klaagschrift, tegen drie maanden of twee jaar in een Nederlandse zaak. -/
@[artikel "5.1.11" 1, artikel "5.1.11" 2, artikel "5.1.11" 3, artikel "5.1.11" 4]
def art5_1_11_klaagschriftTot (kennisgeving : Dag) : Dag := uitersteDag kennisgeving 14

/-- **Art. 5.1.10 lid 1 en 3: mogen de resultaten het land uit?** Na afloop van de klaagtermijn of de beslissing, of, bij geheimhouding, met verlof van de
rechtbank. -/
@[artikel "5.1.10" 1, artikel "5.1.10" 3]
def Overdracht.toegestaan (o : Overdracht) (nu : Dag) : Bool :=
  match o.kennisGegeven with
  | some d => if o.beklagIngediend then o.beklagOnherroepelijkBeslist else decide (art5_1_11_klaagschriftTot d < nu)
  | none => !o.onderVerlofplicht || o.verlofRechtbank

/-- **Zonder kennisgeving en zonder verlof gaat een beslagen voorwerp nooit naar het buitenland.** -/
theorem art5_1_10_verlof (o : Overdracht) (nu : Dag) (h : o.kennisGegeven = none) (g : o.onderVerlofplicht = true) (v : o.verlofRechtbank = false) :
    o.toegestaan nu = false := by simp [Overdracht.toegestaan, h, g, v]

/-- Art. 5.1.10 lid 2 en 4: de voorwerpen moeten terugkomen, tenzij de rechthebbende vermoedelijk niet in Nederland is. -/
@[artikel "5.1.10" 2, artikel "5.1.10" 4]
def art5_1_10_terugzendingBedingen (rechthebbendeVermoedelijkBuitenland : Bool) : Bool := !rechthebbendeVermoedelijkBuitenland

/-! ### Telefoontaps over de grens (art. 5.1.12 en 5.1.13) -/

/-- De voorwaarden bij het doorgeven van een tap op iemand in Nederland (art. 5.1.12 lid 2 en 5.1.13 lid 4). -/
@[artikel "5.1.12" 1, artikel "5.1.12" 2, artikel "5.1.12" 3, artikel "5.1.13" 4]
structure Tapvoorwaarden where
  /-- Gesprekken met geheimhouders (art. 218). -/
  geheimhoudersBeschermd : Bool
  /-- Gesprekken met journalisten (art. 218a). -/
  journalistenBeschermd : Bool
  alleenVoorDitOnderzoek : Bool
  deriving DecidableEq, Repr

/-- De voorwaarden van art. 5.1.12 en 5.1.13; zij noemen art. 218 én 218a. -/
@[artikel "5.1.12" 2, artikel "5.1.13" 4]
def art5_1_13_voorwaarden : Tapvoorwaarden := ⟨true, true, true⟩

/-- Art. 5.1.13 lid 1–3 en 5–7: een buitenlandse kennisgeving gaat naar de rechter-commissaris; zonder machtiging moet het tappen stoppen en mogen de
gegevens niet worden gebruikt. -/
@[artikel "5.1.13" 1, artikel "5.1.13" 2, artikel "5.1.13" 3, artikel "5.1.13" 5, artikel "5.1.13" 6, artikel "5.1.13" 7]
def art5_1_13_gebruikToegestaan (machtigingRC alsnogToegestaanDoorMinister : Bool) : Bool := machtigingRC || alsnogToegestaanDoorMinister

/-- **Wat de rechter-commissaris weigerde, kan de minister alsnog toestaan** (lid 7): de gegevens uit een tap zonder instemming mogen dan toch worden
gebruikt. -/
theorem art5_1_13_minister : art5_1_13_gebruikToegestaan false true = true := rfl

/-- Art. 5.1.14: stukken worden betekend als vergelijkbare Nederlandse stukken, zo mogelijk in persoon als daarom is gevraagd. -/
@[artikel "5.1.14" 1, artikel "5.1.14" 2]
def art5_1_14_inPersoon (gevraagd : Bool) : Bool := gevraagd

/-- Art. 5.1.15 en 5.1.16: na een feit in een vreemd vliegtuig waarvoor de Nederlandse strafwet niet geldt, een onderzoek als voor een feit buiten art. 67
lid 1; geen onderzoek bij een discriminerende strafbepaling, en bij een politieke alleen met machtiging. -/
@[artikel "5.1.15" 1, artikel "5.1.15" 2, artikel "5.1.15" 3, artikel "5.1.16" 1, artikel "5.1.16" 2]
def art5_1_16_onderzoek (discriminerendeBepaling politiekeBepaling machtiging : Bool) : Bool :=
  !discriminerendeBepaling && (!politiekeBepaling || machtiging)

/-! ## Titel 2: gemeenschappelijke onderzoeksteams (art. 5.2.1–5.2.5) -/

/-- De overeenkomst over een onderzoeksteam (art. 5.2.1). -/
@[artikel "5.2.1" 1, artikel "5.2.1" 2, artikel "5.2.1" 3]
structure Onderzoeksteam where
  /-- Een verdrag of kaderbesluit voorziet erin. -/
  grondslag : Bool
  schriftelijk : Bool
  doelEnSamenstelling : Bool
  /-- De bestaansperiode; een team voor onbepaalde tijd bestaat niet. -/
  einde : Option Dag
  vestigingsplaats : Bool
  bevoegdheden : Bool
  /-- Buitenlandse ambtenaren moeten als getuige verschijnen. -/
  verschijningsplicht : Bool
  deriving DecidableEq, Repr

@[artikel "5.2.1" 1, artikel "5.2.1" 2, artikel "5.2.1" 3]
def Onderzoeksteam.geldig (t : Onderzoeksteam) (nu : Dag) : Bool :=
  t.grondslag && t.schriftelijk && t.doelEnSamenstelling && t.einde.any (fun e => decide (nu ≤ e)) && t.vestigingsplaats && t.bevoegdheden &&
    t.verschijningsplicht

/-- Art. 5.2.2: in Nederland gelden dit wetboek en de verdragen. Art. 5.2.3: buitenlandse stukken bewijzen niet meer dan in hun eigen land. -/
@[artikel "5.2.2", artikel "5.2.3", artikel "5.3.15" 1]
def art5_2_3_bewijskracht (nederlands eigenLand : Nat) : Nat := min nederlands eigenLand

/-- Art. 5.2.4: voorlopig direct ter beschikking; bewijs pas na definitieve overdracht, zo nodig met verlof van de rechtbank. -/
@[artikel "5.2.4" 1, artikel "5.2.4" 2, artikel "5.2.4" 3]
def art5_2_4_alsBewijs (definitief verlofNodig verlof : Bool) : Bool := definitief && (!verlofNodig || verlof)

/-- Art. 5.2.5: een tapbevel kan rechtstreeks voor een buitenlands team gelden, onder dezelfde voorwaarden als bij art. 5.1.12. -/
@[artikel "5.2.5" 1, artikel "5.2.5" 2, artikel "5.2.5" 3]
def art5_2_5_voorwaarden : Tapvoorwaarden := art5_1_13_voorwaarden

end Wetgeving.WetboekVanStrafvordering

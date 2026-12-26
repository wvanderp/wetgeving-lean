import Wetgeving.Rijk.Gemeentewet.H17.Vernietiging
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Indeplaatsstelling

/-!
# Wet gemeenschappelijke regelingen, art. 36–39f, 49 en 50h–50k: schorsing en vernietiging

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Art. 36–39f volgen hoofdstuk XVII van de Gemeentewet; hier wordt met die regels gerekend. Art. 49 neemt ze voor provincies over, zonder art. 37. Bij waterschappen (art. 50h–50k) vernietigen gedeputeerde
staten zelf. Welk van de drie geldt in een mengvorm (art. 60, 69, 82 en 92), zegt `Hoofdstuk.regime`.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- Wie een beslissing van een samenwerkingsverband vernietigt. -/
@[artikel "36" 1, artikel "49", artikel "50h" 1]
inductive Vernietiger where
  | kroon | gedeputeerdeStaten
  deriving DecidableEq, Repr

/-- Art. 36 lid 1, 49 en 50h lid 1, en voor de mengvormen art. 60, 69, 82 en 92: de Kroon, of bij waterschappen gedeputeerde staten. -/
@[artikel "36" 1, artikel "49", artikel "50h" 1, artikel "60" 1, artikel "60" 2, artikel "69" 1, artikel "69" 2, artikel "82" 1, artikel "82" 2, artikel "82" 3, artikel "92" 1, artikel "92" 2]
def vernietiger (h : Hoofdstuk) (o : Overdragers) : Option Vernietiger :=
  match h.regime o with
  | some .gemeenten | some .provincies => some .kroon
  | some .waterschappen => some .gedeputeerdeStaten
  | _ => none

/-- Art. 36, 49 en 50h: kan `door` deze beslissing op deze grond en dag vernietigen? Voor de rest gelden de regels van de Awb, ook voor beslissingen die niet op schrift staan. -/
@[artikel "36" 1, artikel "36" 2, artikel "49", artikel "50h" 1, artikel "50h" 2]
def kanVernietigen (h : Hoofdstuk) (o : Overdragers) (door : Vernietiger) (s : Gemeentewet.Beslissingssoort) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (d : Dag) : Bool :=
  s.vernietigbaar && vernietiger h o == some door && Awb.art10_34_bevoegd false true && b.kan g d

/-- **Bij gemeenten kan alleen de Kroon vernietigen, precies als bij een raadsbesluit; bij waterschappen doet de provincie het zelf.** Waar geen toezicht is geregeld (hoofdstuk VI), kan niemand het. -/
theorem vernietigen_wie (o : Overdragers) (s : Gemeentewet.Beslissingssoort) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (d : Dag) (v : Vernietiger) :
    kanVernietigen .gemeenten o .kroon s b g d = Gemeentewet.art268_kanVernietigen s true b g d ∧ kanVernietigen .gemeenten o .gedeputeerdeStaten s b g d = false ∧ kanVernietigen .waterschappen o .kroon s b g d = false ∧
    kanVernietigen .waterschappen o .gedeputeerdeStaten s b g d = Gemeentewet.art268_kanVernietigen s true b g d ∧ kanVernietigen .provincies o .kroon s b g d = Gemeentewet.art268_kanVernietigen s true b g d ∧
    kanVernietigen .alleDrie ⟨true, false, true⟩ v s b g d = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases v <;> simp [kanVernietigen, vernietiger, Hoofdstuk.regime, Gemeentewet.art268_kanVernietigen]

/-- De mengvormen, elk met de provincie, met gemeenten of alleen met waterschappen als overdrager. -/
theorem vernietiger_mengvormen : [vernietiger .gemeentenProvincies ⟨true, true, false⟩, vernietiger .gemeentenProvincies ⟨true, false, false⟩, vernietiger .gemeentenWaterschappen ⟨true, false, true⟩,
    vernietiger .gemeentenWaterschappen ⟨false, false, true⟩, vernietiger .alleDrie ⟨false, false, true⟩, vernietiger .provinciesWaterschappen ⟨false, true, true⟩, vernietiger .provinciesWaterschappen ⟨false, false, true⟩] =
    [some .kroon, some .kroon, some .kroon, some .gedeputeerdeStaten, some .gedeputeerdeStaten, some .kroon, some .gedeputeerdeStaten] := by decide

/-! ## De mededeling van gedeputeerde staten (art. 37) -/

/-- Geldt art. 37? Alleen bij gemeenten; art. 49 slaat het over, want bij provincies zijn gedeputeerde staten zelf deelnemer. -/
@[artikel "37" 1, artikel "49"]
def art37_geldt (h : Hoofdstuk) (o : Overdragers) : Bool := h.regime o == some .gemeenten

/-- **Gedeputeerde staten kunnen een besluit van een samenwerkingsverband van provincies niet stilleggen**, want zij doen er zelf aan mee. Bij gemeenten kunnen zij dat wel, ook in een mengvorm waarin alleen
gemeenten iets overdroegen. -/
theorem art37_waar : let alles : Overdragers := ⟨true, true, true⟩
    Hoofdstuk.europees.filter (art37_geldt · alles) = [.gemeenten, .gemeentenWaterschappen] ∧ Hoofdstuk.europees.filter (art37_geldt · ⟨true, false, false⟩) = [.gemeenten, .gemeentenProvincies, .gemeentenWaterschappen, .alleDrie] := by decide

/-- Art. 37 lid 1: de laatste dag waarop gedeputeerde staten een besluit bij de minister kunnen melden: tien dagen nadat zij het kennen. -/
@[artikel "37" 1]
def meldenUiterlijk (kennis : Dag) : Option Dag := Gemeentewet.Voordrager.uiterlijk .gedeputeerdeStaten kennis

/-- Art. 37 lid 1: wie de mededeling krijgt. De minister, het bestuur en de deelnemers altijd; de uitvoerder en de geadresseerde "zo nodig". -/
@[artikel "37" 1]
inductive Kennisgever where
  | wet (k : Gemeentewet.Kennisnemer)
  | deelnemendeGemeenten
  deriving DecidableEq, Repr

@[inherit_doc Kennisgever, artikel "37" 1]
def meldingAan (zoNodig : Bool) : List Kennisgever :=
  [.wet .minister, .wet .orgaanVanBesluit, .deelnemendeGemeenten] ++ if zoNodig then [.wet .uitvoerendOrgaan, .wet .geadresseerde] else []

/-- **De deelnemers horen het altijd, de burger voor wie het besluit is alleen "zo nodig"**, terwijl zijn vergunning intussen stilligt. Bij een gemeentebesluit moet hij het wel weten (art. 273a lid 1
Gemeentewet). Een besluit dat op 1 december 2026 bekend wordt, kan tot en met 11 december worden gemeld. -/
theorem melding : Kennisgever.wet .geadresseerde ∉ meldingAan false ∧ Kennisgever.wet .geadresseerde ∈ meldingAan true ∧ Kennisgever.deelnemendeGemeenten ∈ meldingAan false ∧
    Gemeentewet.Kennisnemer.geadresseerde ∈ Gemeentewet.Voordrager.meldtAan .gedeputeerdeStaten ∧ meldenUiterlijk (Datum.nr ⟨2026, 12, 1⟩) = some (Datum.nr ⟨2026, 12, 11⟩) := by decide +kernel

/-- Precies wie de mededeling krijgt, zonder en met "zo nodig". -/
theorem melding_ontvangers : meldingAan false = [.wet .minister, .wet .orgaanVanBesluit, .deelnemendeGemeenten] ∧
    meldingAan true = [.wet .minister, .wet .orgaanVanBesluit, .deelnemendeGemeenten, .wet .uitvoerendOrgaan, .wet .geadresseerde] := by decide

/-- Art. 37 lid 2: hoe het na de mededeling met de uitvoering staat: vier weken stil, tenzij de minister eerder groen licht geeft of er wordt geschorst of vernietigd. -/
@[artikel "37" 2]
def uitvoeringNaMelding (m : Gemeentewet.Vernietigingsmededeling) (d : Dag) : Gemeentewet.Uitvoering := m.uitvoering d

/-- Een mededeling van dag 0 met haar einde op dag 28. -/
def voorbeeldmelding : Gemeentewet.Vernietigingsmededeling := { dagtekening := 0, einde := 28 }

/-- **Doet de minister niets, dan gaat het besluit na vier weken door.** -/
theorem uitvoering_naMelding (g : Datum) (h : g = ⟨2026, 12, 11⟩) : Gemeentewet.vierWeken g.nr = some (Datum.nr ⟨2027, 1, 8⟩) ∧ uitvoeringNaMelding voorbeeldmelding 28 = .staakt ∧ uitvoeringNaMelding voorbeeldmelding 29 = .gaatDoor ∧
    uitvoeringNaMelding { voorbeeldmelding with geenRedenen := some 5 } 5 = .gaatDoor ∧ uitvoeringNaMelding { voorbeeldmelding with geschorstOfVernietigd := some 5 } 6 = .volgensKoninklijkBesluit := by
  subst h; decide +kernel

/-- Art. 37 lid 3: legt de aankondiging dat gedeputeerde staten een mededeling overwegen het besluit stil? Hooguit tien dagen, en alleen bij een besluit op grond van een andere wet dat in strijd is met het
recht. -/
@[artikel "37" 3]
def aankondigingLegtStil (a : Gemeentewet.Vooraankondiging) (einde d : Dag) : Bool := a.legtStil einde d

/-- Elke voorwaarde telt: een andere wet, strijd met het recht, binnen de tijd, en nog geen vervolg. -/
theorem aankondiging_elkeEis (w r : Bool) : aankondigingLegtStil ⟨1, w, r, none, none⟩ 11 5 = (w && r) ∧ aankondigingLegtStil ⟨1, true, true, none, none⟩ 11 12 = false ∧ aankondigingLegtStil ⟨1, true, true, none, some 4⟩ 11 5 = false ∧
    aankondigingLegtStil ⟨1, true, true, some 4, none⟩ 11 5 = false := by cases w <;> cases r <;> decide

/-! ## Schorsing en voordracht (art. 38, 39 en 39b) -/

/-- Art. 38 lid 1 en 2: is de voordracht tot schorsing in orde? Van de minister wie het aangaat, na overleg met BZK of met de reden waarom dat niet kon. -/
@[artikel "38" 1, artikel "38" 2, artikel "49"]
def schorsingVoordragen (v : Gemeentewet.Voordracht) : Bool := v.schorsingInOrde false

/-- Art. 39b lid 1: de voordracht tot vernietiging komt van of mede van de minister van BZK. -/
@[artikel "39b" 1, artikel "49"]
def vernietigingVoordragen (v : Gemeentewet.Voordracht) : Bool := v.vernietigingInOrde

/-- Art. 39b lid 2: art. 17 lid 3 van de Wet op de Raad van State geldt niet. -/
@[artikel "39b" 2]
def art39b_lid2_geldtArt17Lid3 : Bool := Gemeentewet.art278_lid2_geldtArt17Lid3

vereist WetOpDeRaadVanState art "17" lid 3 voor art39b_lid2_geldtArt17Lid3 omdat "door art. 39b lid 2 uitgezonderd"

/-- **Een vakminister kan laten schorsen, maar niet alleen laten vernietigen.** Bij spoed mag het overleg achterwege blijven, als de voordracht zegt waarom. -/
theorem voordracht_ministers (o s m : Bool) : schorsingVoordragen ⟨[.wieHetAangaat], o, s, m⟩ = (o || (s && m)) ∧ schorsingVoordragen ⟨[.onzeMinister], true, true, true⟩ = false ∧
    vernietigingVoordragen ⟨[.wieHetAangaat], o, s, m⟩ = false ∧ vernietigingVoordragen ⟨[.wieHetAangaat, .onzeMinister], o, s, m⟩ = true ∧ art39b_lid2_geldtArt17Lid3 = false := by
  cases o <;> cases s <;> cases m <;> decide

/-- Art. 39 en 39c lid 1: geldt een voorziening uit het koninklijk besluit op deze dag? Tijdens de schorsing, en na vernietiging tot het nieuwe besluit werkt. -/
@[artikel "39", artikel "39c" 1]
def voorziening (s : Option Awb.Schorsing) (vernietigd nieuw : Option Dag) (d : Dag) : Bool := Gemeentewet.voorzieningGeldt s vernietigd nieuw d

/-- De voorziening houdt op op de dag dat het nieuwe besluit werkt. -/
theorem voorziening_duur : [4, 5, 9, 10].map (voorziening none (some 5) (some 10)) = [false, true, true, false] ∧ voorziening (some { begin_ := 5, tot := 10 }) none none 7 = true ∧
    voorziening (some { begin_ := 5, tot := 10 }) none none 11 = false := by decide +kernel

/-! ## Bekendmaken (art. 39a, 39d en 50i) -/

/-- Art. 39a en 50i: moet het samenwerkingsverband in zijn publicatieblad melden hoe het afliep? Als een bekendgemaakt besluit na de schorsing niet is vernietigd; bij waterschappen ook als het wél is
vernietigd. -/
@[artikel "39a", artikel "50i"]
def afloopMelden (door : Vernietiger) (bekendgemaakt : Bool) (s : Option Awb.Schorsing) (vernietigd : Bool) (d : Dag) : Bool :=
  (door == .gedeputeerdeStaten && bekendgemaakt && vernietigd) || s.any (Gemeentewet.art277_kennisgevingNodig bekendgemaakt · vernietigd d)

/-- Art. 39d: het koninklijk besluit tot schorsing, opheffing, verlenging of vernietiging staat in de Staatscourant. -/
@[artikel "39d"]
def koninklijkBesluitIn (b : Gemeentewet.Staatscourantbesluit) : String := Gemeentewet.publicatieblad (some b)

/-- **Vernietigt de Kroon, dan leest men dat in de Staatscourant; vernietigt de provincie, dan moet het samenwerkingsverband het zelf melden.** -/
theorem afloop_melden : afloopMelden .kroon true none true 20 = false ∧ afloopMelden .gedeputeerdeStaten true none true 20 = true ∧ afloopMelden .gedeputeerdeStaten false none true 20 = false ∧
    afloopMelden .kroon true (some { begin_ := 5, tot := 10 }) false 11 = true ∧ afloopMelden .kroon true (some { begin_ := 5, tot := 10 }) false 10 = false ∧ afloopMelden .kroon false (some { begin_ := 5, tot := 10 }) false 11 = false ∧
    ∀ b : Gemeentewet.Staatscourantbesluit, koninklijkBesluitIn b = "Staatscourant" := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide, fun b => rfl⟩

/-! ## Na de vernietiging (art. 39c, 39e en 50k) -/

/-- Art. 39e lid 1 en 50k: moet het bestuur opnieuw besluiten? Bij waterschappen altijd. Anders niet als het koninklijk besluit in de plaats treedt of een nieuw besluit uitsluit (art. 39c lid 2 en 3). -/
@[artikel "39e" 1, artikel "39c" 2, artikel "39c" 3, artikel "50k"]
def moetOpnieuwBesluiten (door : Vernietiger) (g : Gemeentewet.Vernietigingsgevolg) : Bool := door == .gedeputeerdeStaten || g.moetOpnieuwBesluiten

/-- Art. 39c lid 2: het koninklijk besluit kan alleen in de plaats treden als er voor het bestuur niets meer te kiezen valt. -/
@[artikel "39c" 2]
def magInDePlaats (g : Gemeentewet.Vernietigingsgevolg) : Bool := g.geldig

/-- **Gedeputeerde staten kunnen een besluit wel vernietigen, maar niet vervangen**: het bestuur moet altijd opnieuw besluiten. De Kroon kan het in de plaats laten treden, als er geen beleidsvrijheid is. -/
theorem opnieuw_besluiten (v : Bool) : moetOpnieuwBesluiten .kroon {} = true ∧ moetOpnieuwBesluiten .kroon { inDePlaats := true } = false ∧ moetOpnieuwBesluiten .kroon { geenNieuwBesluit := true } = false ∧
    moetOpnieuwBesluiten .gedeputeerdeStaten { geenNieuwBesluit := true } = true ∧ moetOpnieuwBesluiten .gedeputeerdeStaten { inDePlaats := true } = true ∧ magInDePlaats { inDePlaats := true, beleidsvrijheid := v } = !v ∧
    magInDePlaats { beleidsvrijheid := v } = true := by cases v <;> decide

/-- Art. 39c lid 4 en 39e lid 2, met art. 49 onder b en c: kan op dag `d` worden ingegrepen als het bestuur de aanwijzing of de termijn negeert? De regels van de indeplaatsstelling gelden dan overeenkomstig.
Bij waterschappen kent de wet deze weg niet. -/
@[artikel "39c" 4, artikel "39e" 2, artikel "49"]
def ingrijpenNaVernietiging (door : Vernietiger) (g : Gemeentewet.Vernietigingsgevolg) (i : Gemeentewet.Indeplaatsstelling) (d : Dag) : Bool := door == .kroon && Gemeentewet.naVernietigingIngrijpen g i d

/-- **Zonder termijn in het koninklijk besluit is het nieuwe besluit niet af te dwingen.** Met een termijn van twintig dagen wel, vanaf dag 21; een genegeerde aanwijzing is genoeg. -/
theorem ingrijpen_naVernietiging : let i := voorbeeldbesluit
    ingrijpenNaVernietiging .kroon {} i 21 = false ∧ ingrijpenNaVernietiging .kroon { termijn := some 20 } i 21 = true ∧ ingrijpenNaVernietiging .kroon { termijn := some 20 } i 20 = false ∧
    ingrijpenNaVernietiging .kroon { termijn := some 20, nieuwBesluit := some 19 } i 21 = false ∧ ingrijpenNaVernietiging .kroon { aanwijzing := some false } i 21 = true ∧ ingrijpenNaVernietiging .kroon { aanwijzing := some true } i 21 = false ∧
    ingrijpenNaVernietiging .gedeputeerdeStaten { termijn := some 20 } i 21 = false := by decide

/-- Art. 39c lid 5: worden besluiten op grond van een vernietigd voorschrift meevernietigd? Alleen als het koninklijk besluit dat bepaalt. -/
@[artikel "39c" 5]
def meevernietigd (algemeneStrekking bepaald opGrondOf : Bool) : Bool := Gemeentewet.art278a_lid5_meevernietigd algemeneStrekking bepaald opGrondOf

/-- Een vergunning op grond van een vernietigde verordening van het samenwerkingsverband blijft dus in beginsel gelden. -/
theorem meevernietigd_eisen (a b c : Bool) : meevernietigd a b c = (a && b && c) := rfl

/-! ## Beroep (art. 39f en 50j) -/

/-- Art. 39f en 50j: kan een belanghebbende in beroep tegen de vernietiging? "In afwijking van artikel 8:4, eerste lid, onderdeel d" Awb. Voor schorsing blijft dat artikel gelden. -/
@[artikel "39f", artikel "50j"]
def beroepTegen (t : Gemeentewet.Toezichtsbesluit) (belanghebbende : Bool) (b : Awb.BeroepenBesluit) : Bool := t.beroepMogelijk belanghebbende b

/-- **Tegen vernietiging kan men naar de rechter, tegen schorsing niet.** -/
theorem beroep_vernietiging (b : Awb.BeroepenBesluit) (h : Awb.Beroepsuitsluiting.schorsingOfVernietiging ∈ b.uitsluitingen) : beroepTegen .vernietiging268 true b = true ∧ beroepTegen .schorsing true b = false ∧
    beroepTegen .vernietiging268 false b = false := by
  have := Gemeentewet.Toezichtsbesluit.schorsingGeenBeroep b h
  exact ⟨this.1, this.2, by simp [beroepTegen, Gemeentewet.Toezichtsbesluit.beroepMogelijk]⟩

end Wetgeving.WetGemeenschappelijkeRegelingen

import Wetgeving.Rijk.WetBasisregistratiePersonen.H04.Slotbepalingen
import Wetgeving.Rijk.WetBasisregistratiePersonen.H04.Toezicht

/-!
# Wet BRP: de hoofdstukken naast elkaar

Stellingen over begrippen en plichten uit de hele wet. Dit bestand hangt van alle andere af en geen ander bestand van dit.
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## Begrippen (art. 1.1) -/

/-- **Iemand hoort bij Bonaire zolang hij daar leeft en niet is vertrokken.** Overlijdt hij of vertrekt hij, dan is hij niet-ingezetene, net als wie nergens in het Koninkrijk een
adres heeft. -/
theorem art1_1_ab_overledenOfVertrokken : let p : Persoonslijststatus := { adresInNederlandseGemeente := false, adresInOpenbaarLichaam := true }
    p.vorm = .openbaarLichaam ∧ ({ p with overlijdenActueel := true } : Persoonslijststatus).vorm = .nietIngezetene ∧
    ({ p with vertrekOpenbaarLichaamActueel := true } : Persoonslijststatus).vorm = .nietIngezetene ∧
    ({ p with adresInOpenbaarLichaam := false } : Persoonslijststatus).vorm = .nietIngezetene := by decide

/-- **Een arbeidsmigrant die een maand in een pension slaapt, heeft daar een tijdelijk verblijfsadres.** De helft van de nachten is te weinig, 122 nachten in een half jaar te veel; dan
moet hij zich als ingezetene laten inschrijven (art. 2.38). Een woon- of briefadres is nooit een tijdelijk verblijfsadres. -/
theorem art1_1_z_pension : let v : Verblijfplaats Unit := { adres := (), woont := false, nachtenMaand := 16, nachtenHalfJaar := 121 }
    art1_1_z_tijdelijkVerblijfsadres {} v true false = true ∧ art1_1_z_tijdelijkVerblijfsadres {} { v with nachtenMaand := 15 } true false = false ∧
    art1_1_z_tijdelijkVerblijfsadres {} { v with nachtenHalfJaar := 122 } true false = false ∧ art2_38_aangifteplicht {} 122 {} = true ∧
    art1_1_z_tijdelijkVerblijfsadres {} v true true = false := by decide

/-- **Meepraten mag precies wie meebetaalt, op de ontvangers van art. 3.14 na** (art. 1.14 en 1.15). -/
theorem art1_15_art1_14 (g : Verstrekkingsgrond) : art1_15_overlegpartner g = (art1_14_bijdrageplichtig g && g != .art3_14) := by cases g <;> decide

/-! ## De bronnen (art. 2.7–2.9) -/

/-- **Een Nederlandse akte gaat voor alles, en een echte akte voor een gewoon geschrift.** Wat er niet is, kan ook geen bron zijn. -/
theorem art2_8_rangorde : art2_8_lid2_toegestaneBron [.nlAkte, .buitenlandseAkte] .buitenlandseAkte = false ∧
    art2_8_lid2_toegestaneBron [.nlAkte, .nlUitspraak] .nlUitspraak = false ∧
    art2_8_lid2_toegestaneBron [.nlUitspraak, .buitenlandsGeschrift] .buitenlandsGeschrift = false ∧
    art2_8_lid2_toegestaneBron [.buitenlandsGeschrift] .nlAkte = false := by decide

/-- **Bij een levenloos geboren kind is de volgorde streng**: elk stuk wijkt voor het vorige. -/
theorem art2_8a_rangorde : art2_8a_lid2_toegestaneBron [.overlijdensregister, .buitenlandseAkte] .buitenlandseAkte = false ∧
    art2_8a_lid2_toegestaneBron [.buitenlandseAkte, .buitenlandsGeschrift] .buitenlandsGeschrift = false ∧
    art2_8a_lid2_toegestaneBron [.buitenlandsGeschrift, .verklaringOnderEed] .verklaringOnderEed = false ∧
    art2_8a_lid2_toegestaneBron [.buitenlandsGeschrift, .verklaringOnderEed] .buitenlandsGeschrift = true ∧ art2_8a_lid3_naamBron false = "opgave van de ouder" := by
  decide

/-- **Wie geen enkel verblijfsrecht heeft, moet de verklaring over een schijnhuwelijk wel afleggen.** -/
theorem art2_9_zonderVerblijfsrecht : art2_9_lid2_c_verblijf { status := .andere, vergunningen := [] } 100 = false := by decide

/-- **Elk administratief gegeven kan volgens de maatregel verdwijnen; van de algemene gegevens kan dat alleen bij kiesrecht, paspoort en identiteitskaart.** -/
theorem art2_7_lid4_wat (a : Art2_7_AdministratiefGegeven) (g : Art2_7_AlgemeenGegeven) : art2_7_lid4_verwijderingBijAmvb (.administratief a) = true ∧
    (art2_7_lid4_verwijderingBijAmvb (.algemeen g) = true ↔ g = .kieswet ∨ g = .paspoortwet ∨ g = .identiteitskaart) := by
  cases a <;> cases g <;> decide

/-! ## Plichten en boete (art. 2.44–2.52 en 4.17) -/

/-- **Op elke informatieplicht van de burger staat een boete.** In persoon komen hoeft niet voor het hoofd van een instelling en voor nabestaanden, voor alle anderen kan het worden gevraagd. -/
theorem art2_44_51_beboetbaar : art2_44_51_informatieplichten.all (fun p => art4_17_a_artikelen.any (p.artikel.startsWith ·)) = true ∧
    (art2_44_51_informatieplichten.filter (!·.inPersoon)).map (·.artikel) =
      ["2.50: hoofd van een aangewezen instelling of bedrijf", "2.51: nabestaanden van een in het buitenland overleden ingezetene"] ∧
    art2_44_51_informatieplichten.contains art2_46_plicht = true := by decide +kernel

/-- **€ 325 is het maximum, € 326 is te veel**, ook voor wie bewust een ander op zijn adres laat staan. -/
theorem art4_17_grens (f : Art4_17_Feit) : art4_17_boeteToegestaan f 326 = false ∧ art4_17_boeteToegestaan (.bewustToelatenOnjuisteInschrijving true) 325 = true := by
  simp [art4_17_boeteToegestaan, art4_17_maximumEuro, art4_17_beboetbaar]

/-! ## Rechten en de AVG -/

/-- **Aan een verzoek om inzage is pas voldaan als het antwoord volledig is, binnen vier weken komt en bij de juiste persoon.** De termijn is korter dan de maand van de AVG. -/
theorem art2_55_driemaalGoed (verzoek antwoord : Dag) (v : AVG.Art15_Verwerking) (a : AVG.Art15_Antwoord) (i : Bool) :
    art2_55_inzageVoldaan verzoek antwoord v a i = true ↔ i = true ∧ antwoord ≤ verzoek + 28 ∧ AVG.art15_voldaan v a = true := by
  simp [art2_55_inzageVoldaan, art2_55_59_termijn, weken, and_assoc]
  exact fun _ _ => ⟨of_decide_eq_true, decide_eq_true⟩

/-- **Bevriezen van gegevens kan niet, verbeteren wel.** Het recht op beperking (art. 18 AVG) geldt voor de bijhouding noch voor de verstrekking; rectificatie blijft voor alle drie de
groepen mogelijk. -/
theorem art2_58a_art3_20a : art2_58a_avgArt18VanToepassing = false ∧ art3_20a_avgArt18VanToepassing = false ∧
    art2_81_verzoekMogelijk .rectificatie = true ∧ art2_86_verzoekMogelijk .rectificatie = true := by decide

/-- **Art. 37 van de Uitvoeringswet AVG hoort bij wie gegevens verwerkt, niet bij de toezichthouder** (art. 1.13 en 4.1 lid 1). -/
theorem art1_13_art4_1 : art4_1_lid1_uavgArtikelen.contains art1_13_uavgArtikel = false ∧ art4_1_lid1_uavgArtikelen.contains 38 = true := by decide

/-- **Voor een kosteloos verzoek mag niemand geld vragen**, ook niet aan een niet-ingezetene (art. 2.79 lid 3). -/
theorem art2_79_kosteloos : art2_79_rechtenToegestaan true = false ∧ art2_79_rechtenToegestaan false = true := by decide

/-! ## Verstrekking (hoofdstuk 3) -/

/-- **Statistiek mag, zolang niemand erin te herkennen is.** -/
theorem art3_14_herkenbaar : art3_14_toegestaan true = false ∧ art3_14_toegestaan false = true := by decide

/-- **Tegen een weigering om gegevens te geven staat altijd bezwaar open**, ook als zij niet op rechtsgevolg is gericht (art. 3.18). Hetzelfde geldt voor de verzoeken van de burger zelf (art.
3.24). Bij iets anders beslist art. 1:3 Awb. -/
theorem art3_18_art3_24_besluit (v : Art3_19_Verzoek) (f : Awb.Besluitfeiten) : art3_18_besluitAwb true f ∧ art3_24_besluitAwb (some v) f ∧
    (art3_18_besluitAwb false f ↔ Awb.art1_3_besluit f) ∧ (art3_24_besluitAwb none f ↔ Awb.art1_3_besluit f) :=
  ⟨.inl rfl, .inl rfl, by simp [art3_18_besluitAwb], by simp [art3_24_besluitAwb]⟩

/-- **Ook wat vandaag is verstrekt, hoort de burger vandaag.** -/
theorem art3_22_vandaag : art3_22_binnenPeriode (Datum.nr ⟨2026, 12, 31⟩) (Datum.nr ⟨2026, 12, 31⟩) = true := by decide +kernel

/-- **Alleen de beheerder van een basisadministratie krijgt geen kostenregeling** (art. 3.12 lid 4 noemt lid 1 niet), waar in het Koninkrijk hij ook zit. -/
theorem art3_12_lid4_lid1Niet (g : CaribischGebied) : art3_12_kostenregeling (.basisadministratie g) = false ∧ art3_12_kostenregeling (.autoriteitAndereTaak g) = true := ⟨rfl, rfl⟩

/-! ## Toezicht, overgang en archief (hoofdstuk 4) -/

/-- Art. 4.1 lid 1: art. 14 tot en met 21 en art. 38 van de Uitvoeringswet AVG, en geen andere. -/
theorem art4_1_lid1_reeks : art4_1_lid1_uavgArtikelen = (List.range 8).map (14 + ·) ++ [38] := by decide

/-- **Uit het schakelregister mag meer dan uit het kaartenarchief** (art. 4.5 lid 3 en 4). -/
theorem art4_5_kaartenarchief : art4_5_lid3beperking .persoonskaartenarchief = true ∧ art4_5_lid3beperking .persoonsregister = true ∧
    art4_5_lid3beperking .schakelregister = false := by decide

/-- **Het administratienummer verdwijnt pas als de laatste van twee data voorbij is.** Tot die dag, maar niet meer op die dag, mag een overheidsorgaan het gebruiken; een derde alleen als het nodig
is om de juiste gegevens te krijgen. -/
theorem art4_9_laatsteDatum : let d : Art4_9_Data := { ingezetenen := some 10, nietIngezetenen := some 20 }
    art4_9_aNummerGebruik d 15 true false = true ∧ art4_9_aNummerGebruik d 15 false false = false ∧ art4_9_aNummerGebruik d 15 false true = true ∧
    art4_9_aNummerGebruik d 20 true true = false ∧ art4_9_opnemen d .ingezetene 9 = true ∧ art4_9_opnemen d .ingezetene 10 = false := by decide

/-- **Een oude toestemming voor een vaste stroom blijft kosteloos** (art. 4.10 met 3.17), voor een overheidsorgaan (art. 91) en voor een derde (art. 99). -/
theorem art4_10_kosteloos : art4_10_nieuweGrond 91 = some .art3_2 ∧ art4_10_nieuweGrond 99 = some .art3_3 ∧
    [91, 99].all (fun a => (art4_10_nieuweGrond a).any (art3_17_kosteloos · false)) = true := by decide

/-- **Een verslag hoeft niet meer als er al een wetsvoorstel ligt** (art. 4.16a lid 5). -/
theorem art4_16a_lid5_verslag : art4_16a_verslagNodig true = false ∧ art4_16a_verslagNodig false = true := by decide

/-- **De archieftermijn begint bij wie het eerst komt: overlijden of de honderdste verjaardag.** Een inwoner die op zijn honderdste in Spanje woonde, terugkwam en op zijn 101e overleed, telt vanaf
zijn verjaardag; wie nog leeft in Spanje ook. Leeft hij hier, dan begint er nog niets. -/
theorem art4_18_honderdste : let g := Datum.nr ⟨1920, 3, 1⟩
    art4_18_aanvang { geboorte := g, overlijden := some (Datum.nr ⟨2021, 5, 1⟩), bijOverlijden := .ingezetene, op100 := .nietIngezetene } = some (Datum.nr ⟨2020, 3, 1⟩) ∧
    art4_18_aanvang { geboorte := g, overlijden := none, bijOverlijden := .ingezetene, op100 := .nietIngezetene } = some (Datum.nr ⟨2020, 3, 1⟩) ∧
    art4_18_aanvang { geboorte := g, overlijden := none, bijOverlijden := .ingezetene, op100 := .ingezetene } = none := by decide +kernel

/-! ## Het administratienummer van een eilander (art. 2.85 en 4.9) -/

/-- **Bevinding: een nieuw administratienummer van een eilander hoeft naar de letter niet te worden bijgewerkt.** Art. 2.85 lid 2 noemt de administratienummers van het eiland (onderdeel 8°), maar
alleen voor zover art. 2.84 lid 1 ze kent. Daar staan zij niet: het nummer wordt opgenomen op grond van art. 4.9 lid 3. -/
theorem art2_85_lid2_administratienummer (op : Dag) :
    art2_85_lid2_onderdelen.contains WetBasisadministratiesPersoonsgegevensBES.AlgemeenGegevenBES.administratienummers.onderdeel = true ∧
    art2_85_lid1_overgenomen .administratienummers = none ∧ art4_9_opnemen {} .openbaarLichaam op = true := ⟨by decide, rfl, rfl⟩

/-! ## Regelgeving -/

/-- **De Kamers hebben overal vier weken**: bij profielen (art. 2.37c en 2.37f), bij verstrekking aan derden (art. 3.3) en bij experimenten (art. 4.16a). -/
theorem voorhang_overalGelijk (o : Art4_16a_Oogmerk) (n : Nat) : art2_37c_voorhangDagen = voorhangDagen ∧ art2_37f_voorhangDagen = voorhangDagen ∧
    ((Art4_16a_Experiment.toegestaan ⟨o, [], 4, true, n⟩) = true ↔ 28 ≤ n) := by
  simp [art2_37f_voorhangDagen, art2_37c_voorhangDagen, voorhangDagen, weken, Art4_16a_Experiment.toegestaan]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

end Wetgeving.WetBasisregistratiePersonen

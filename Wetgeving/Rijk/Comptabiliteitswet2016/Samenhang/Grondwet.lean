import Wetgeving.Rijk.Comptabiliteitswet2016.H07.Onderzoek
import Wetgeving.Rijk.Comptabiliteitswet2016.H07.Rekenkamer
import Wetgeving.Rijk.Grondwet.H02.KoninklijkGezag
import Wetgeving.Rijk.Grondwet.H04.Colleges
import Wetgeving.Rijk.Grondwet.H05.Bestuur

/-!
# De Comptabiliteitswet als uitwerking van de Grondwet (art. 76–78 en 105)

De Grondwet laat de wet de begroting, de verantwoording en de Algemene Rekenkamer regelen. Hier staat of dat klopt.
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- **De begroting komt op de dag die de Grondwet noemt.** Art. 2.23 wijst dezelfde derde dinsdag van september aan; van de mogelijkheid om een eerdere dag te kiezen maakt de wet geen gebruik. -/
theorem prinsjesdag_alsGrondwet (jaar : Nat) (r d : Dag) (m : Bool) : Grondwet.art105_lid2_tijdig jaar none d = true ↔ d = Cyclusstuk.begrotingswetten.uiterlijk (jaar + 1) r m := by
  show decide (d = Grondwet.art65_derdeDinsdag jaar) = true ↔ d = Grondwet.art65_derdeDinsdag jaar
  exact decide_eq_true_iff

/-- **Vier namen erin, drie eruit, en geen enkele hoeft van de lijst te komen.** De Rekenkamer beveelt ten minste vier kandidaten aan, de Tweede Kamer draagt er drie voor, en de regering kiest daaruit. De Kamer mag iemand voordragen die de Rekenkamer niet noemde; de regering kan niemand benoemen buiten de drie. -/
theorem benoeming_vierDrieEen : Grondwet.voordrachtTweedeKamer .lidAlgemeneRekenkamer = some 3 ∧ aanbevelingInOrde [1, 2, 3] = false ∧ aanbevelingInOrde [1, 2, 3, 4] = true ∧ Grondwet.benoemingGeldig .lidAlgemeneRekenkamer .regering 9 [1, 2, 9] = true ∧ Grondwet.benoemingGeldig .lidAlgemeneRekenkamer .regering 4 [1, 2, 9] = false ∧
    Grondwet.benoemingGeldig .lidAlgemeneRekenkamer .regering 1 [1, 2, 3, 4] = false ∧ (Rekenkamer.mk 3 0 true).voltallig = true := by decide

/-- De reden voor vertrek in de woorden van de Grondwet. -/
def Vertrekreden.alsGrondwet : Vertrekreden → Grondwet.Ontslaggrond
  | .eigenVerzoek => .eigenVerzoek
  | .leeftijd => .leeftijd
  | .wrraGrond | .ongewensteBetrekking => .gevalBijDeWet
  | .politiekeOnvrede => .andere

/-- **De regering kan een lid van de Rekenkamer niet wegsturen.** Voor elke reden wijst de wet hetzelfde orgaan aan als de Grondwet: de Hoge Raad bij gedwongen ontslag, de regering alleen op verzoek of bij zeventig jaar, en niemand bij politieke onvrede. -/
theorem ontslag_alsGrondwet (r : Vertrekreden) : Grondwet.ontslagDoor .lidAlgemeneRekenkamer r.alsGrondwet = r.doorHogeRaad.map fun hr => if hr then .hogeRaad else .regering := by cases r <;> rfl

/-- **De Kamers krijgen het Financieel jaarverslag soms voordat de rekening is goedgekeurd.** De Grondwet laat de "door de Algemene Rekenkamer goedgekeurde rekening" overleggen. Volgens deze wet biedt de minister het jaarverslag uiterlijk 21 mei aan, terwijl de verklaring er op 1 juni nog niet hoeft te zijn (art. 7.15 lid 2).
Pas de decharge wacht erop. -/
theorem goedkeuring_naAanbieding (jaar : Nat) (r : Dag) (d : Decharge) (h : d.verklaring = verklaringAfgegeven (rapportOp1Juni false)) : Grondwet.art105_lid3_rekeningOverlegbaar (verklaringAfgegeven (rapportOp1Juni false)) = false ∧ Grondwet.art105_lid3_rekeningOverlegbaar (verklaringAfgegeven (rapportOp1Juni true)) = true ∧
    Cyclusstuk.financieelJaarverslag.uiterlijk jaar r false < Cyclusstuk.rapportRekenkamer.uiterlijk jaar r false ∧ d.verleend = false := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (rekenkamer_naVerantwoordingsdag jaar r).1
  · have h' : d.verklaring = false := h
    simp [Decharge.verleend, Decharge.mogelijk, h']

/-- Een decharge kan dus alleen als ook aan art. 105 lid 3 Grondwet is voldaan. -/
theorem decharge_naGoedkeuring (d : Decharge) (h : d.verleend = true) : Grondwet.art105_lid3_rekeningOverlegbaar d.verklaring = true := ((decharge_eisen d).1.1 h).1

/-- Art. 78 Grondwet: de inrichting, samenstelling en bevoegdheid van de Rekenkamer staan in een wet. Zij heeft drie gewone leden (art. 7.1), besluit bij meerderheid met een beslissende stem van de president (art. 7.9) en kan alles bij het Rijk onderzoeken (art. 7.18). -/
theorem inrichting_alsGrondwet (p a : Bool) : (Grondwet.inrichtingCollege .algemeneRekenkamer).nageleefd (some .wet) = true ∧ (Grondwet.inrichtingCollege .algemeneRekenkamer).nageleefd none = false ∧ (Rekenkamer.mk 3 3 true).voltallig = true ∧ (Rekenkamer.mk 3 4 true).voltallig = false ∧ (Collegestemming.mk (collegeleden 3 0) 2 1 1 p).aangenomen = p ∧
    Onderzoeksbron.rijk.toegang true true a = true := by cases p <;> cases a <;> decide

/-- **Staken de stemmen, dan is een wetsvoorstel verworpen, maar neemt de Rekenkamer toch een besluit.** Het quorum is hetzelfde: meer dan de helft van de leden. -/
theorem staken_andersDanKamer (n a v : Nat) (h : n < 2 * a) : Grondwet.art67_lid2_aangenomen ⟨n, a, v, v⟩ = false ∧ (Collegestemming.mk n a v v true).aangenomen = true ∧ (Collegestemming.mk n a v v true).quorum = Grondwet.art67_lid1_quorum ⟨n, a, v, v⟩ := by
  simp [Grondwet.art67_lid2_aangenomen, Grondwet.art67_lid1_quorum, Collegestemming.aangenomen, Collegestemming.quorum, h]

/-- **Een minister kan niemand op de loonlijst van het koningshuis zetten.** De uitkeringen staan in de begroting van de Koning (art. 2.9), maar wie er een krijgt, moet de wet zelf bepalen; alleen de regels over de hoogte mogen lager worden uitgewerkt. -/
theorem koningsbegroting_ontvangers : Koningsuitgave.uitkering.inBegrotingKoning = true ∧ Grondwet.art40_lid1_ontvangers.nageleefd (some .krachtensWet) = false ∧ Grondwet.art40_lid1_ontvangers.nageleefd (some .wet) = true ∧ Grondwet.art40_lid1_uitkeringen.nageleefd (some .krachtensWet) = true ∧ Koningsuitgave.ander.inBegrotingKoning = false := by decide

end Wetgeving.Comptabiliteitswet2016

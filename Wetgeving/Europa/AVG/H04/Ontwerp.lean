import Basis.Verwijzing

/-!
# Algemene verordening gegevensbescherming, art. 25: bescherming door ontwerp en door standaardinstellingen

Bron: Verordening (EU) 2016/679, Nederlandse tekst (CELEX 32016R0679), opgehaald bij het
Publicatiebureau van de EU. Latere rectificaties zijn niet verwerkt.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679>
-/

namespace Wetgeving.AVG

/-- Art. 25 lid 1 en 2: de verwerkingsverantwoordelijke treft passende maatregelen om de beginselen doeltreffend uit te voeren (ontwerp), en zorgt
dat "in beginsel alleen persoonsgegevens worden verwerkt die noodzakelijk zijn" (standaardinstellingen). Of maatregelen passend zijn, is een oordeel. -/
@[artikel "25" 1, artikel "25" 2]
def art25_voldaan (passendOntwerp standaardAlleenNoodzakelijk : Bool) : Bool := passendOntwerp && standaardAlleenNoodzakelijk

/-- **Een goed ontwerp dat standaard te veel opslaat, voldoet niet**, en goede standaardinstellingen redden een slecht ontwerp niet. -/
theorem art25_allebei (o s : Bool) : art25_voldaan o s = true ↔ o = true ∧ s = true := by cases o <;> cases s <;> decide

end Wetgeving.AVG

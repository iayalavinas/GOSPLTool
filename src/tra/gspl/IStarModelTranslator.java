package tra.gspl;



import java.io.BufferedReader;
import java.io.File;
import java.io.FileReader;
import java.io.FileWriter;
import java.io.IOException;
import java.io.PrintWriter;
import java.util.HashMap;
import java.util.Iterator;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.StringTokenizer;

import ilp.gospl.*;
import istar.gospl.*;



public class IStarModelTranslator {

	private ILPProblem problem;
	private IStarModel model;
	private Double bigM = 100000d;

	public IStarModelTranslator(ILPProblem p, IStarModel m) {
		problem = p;
		model = m;
	}

	public void translate() {
		HashMap<String, Actor> actorList = model.getActorList();
		Iterator<Actor> actorIterator = actorList.values().iterator();
		while (actorIterator.hasNext()) {
			Actor actor = actorIterator.next();
			// we add actor to the log structures
			Integer id = problem.getIndex(actor.getId());
			problem.addBoundingConstraint(id, 0, 100);
			// refinements
			addRefinementsBigM(actor);
			// contributions
			addContributions(actor);
			// actor constraint
			addActorConstraint(actor);
			// TO-DO
			// needed-by
			// qualifications

		}
		// add social dependencies
		addDependencies(model);
	}

	// El or refinement se comporta como una restricción de máximo.
	private void addMaxConstraint(Refinement ref) {
		List<Term> fakeConstraintList = new LinkedList<Term>();
		// se añade el padre al problema
		Integer parentIndex = problem.getIndex(ref.getParent().getId());
		if (!problem.isBounded(parentIndex)) {
			problem.addBoundingConstraint(parentIndex, 0, 100);
		}
		// para cada componente del refinamiento
		for (int i = 0; i < ref.getOrRefinements().size(); i++) {
			// se añadel el hijo al problema
			GoalTaskElement child = ref.getOrRefinements().get(i);
			Integer childIndex = problem.getIndex(child.getId());
			if (!problem.isBounded(childIndex)) {
				problem.addBoundingConstraint(childIndex, 0, 100);
			}
			// 1. se añade children_i - parent <= 0
			List<Term> termList = new LinkedList<Term>();
			termList.add(new Term(1d, childIndex));
			termList.add(new Term(-1d, parentIndex));
			LinearConstraint lc = new LinearConstraint(termList, 0, Comparator.LowerOrEqual);
			problem.addConstraint(lc);
			// 2. Se añade una variable ficticia que solo puede tomar los valores 0 y 1.
			IntentionalElement fakeChild = new IntentionalElement("fake_" + child.getId(), "Fake variable for max");
			Integer fakeChildIndex = problem.getIndex(fakeChild.getId());
			problem.addBoundingConstraint(fakeChildIndex, 0, 1);
			// 3. Se añade la constraint BigM: y-children_I-BigM*fake_i <=BigM
			termList = new LinkedList<Term>();
			termList.add(new Term(1d, parentIndex));
			termList.add(new Term(-1d, childIndex));
			termList.add(new Term(bigM, fakeChildIndex));
			lc = new LinearConstraint(termList, bigM.intValue(), Comparator.LowerOrEqual);
			problem.addConstraint(lc);
			// 4. Se añade la fake a su restricción global
			fakeConstraintList.add(new Term(1d, fakeChildIndex));
		}
		// 5. Se añade la restricción sum_fakeChild_i=1
		problem.addEqualityConstraint(new LinearConstraint(fakeConstraintList, 1, Comparator.Equal));
		if (fakeConstraintList.size() == 1) {
			System.out.println("El problema es para " + ref.getParent().getId());
		}

	}

	private void addMinConstraint(Refinement ref) {
		List<Term> fakeConstraintList = new LinkedList<Term>();
		// se añade el padre al problema
		Integer parentIndex = problem.getIndex(ref.getParent().getId());
		if (!problem.isBounded(parentIndex)) {
			problem.addBoundingConstraint(parentIndex, 0, 100);
		}
		// para cada componente del refinamiento
		for (int i = 0; i < ref.getAndRefinements().size(); i++) {
			// se añadel el hijo al problema
			GoalTaskElement child = ref.getAndRefinements().get(i);
			Integer childIndex = problem.getIndex(child.getId());
			if (!problem.isBounded(childIndex)) {
				problem.addBoundingConstraint(childIndex, 0, 100);
			}
			// 1. Se añade paren-children_i<=0
			List<Term> termList = new LinkedList<Term>();
			termList.add(new Term(1d, parentIndex));
			termList.add(new Term(-1d, childIndex));
			LinearConstraint lc = new LinearConstraint(termList, 0, Comparator.LowerOrEqual);
			problem.addConstraint(lc);
			// 2. Se añade una variable ficticia que solo puede tomar los valores 0 y 1.
			IntentionalElement fakeChild = new IntentionalElement("fake_" + child.getId(), "Fake variable for min");
			Integer fakeChildIndex = problem.getIndex(fakeChild.getId());
			problem.addBoundingConstraint(fakeChildIndex, 0, 1);
			// 3. Se añade la constraint de BigM: children_i-parent+bigM*fake_i<=bigM
			termList = new LinkedList<Term>();
			termList.add(new Term(-1d, parentIndex));
			termList.add(new Term(1d, childIndex));
			termList.add(new Term(bigM, fakeChildIndex));
			lc = new LinearConstraint(termList, bigM.intValue(), Comparator.LowerOrEqual);
			problem.addConstraint(lc);
			// 4. Se añade la fake a su restricción global
			fakeConstraintList.add(new Term(1d, fakeChildIndex));
		}
		// 5. Se añade la restricción sum_fakeChild_i=1
		problem.addEqualityConstraint(new LinearConstraint(fakeConstraintList, 1, Comparator.Equal));
		if (fakeConstraintList.size() == 1) {
			System.out.println("El problema es para " + ref.getParent().getId());
		}
	}

	private void addUnaryRefinement(Refinement ref) {
		GoalTaskElement child = (ref.getOrRefinements().size() == 1 ? ref.getOrRefinements().get(0)
				: ref.getAndRefinements().get(0));
		Integer parentIndex = problem.getIndex(ref.getParent().getId());
		if (!problem.isBounded(parentIndex)) {
			problem.addBoundingConstraint(parentIndex, 0, 100);
		}
		Integer childIndex = problem.getIndex(child.getId());
		if (!problem.isBounded(childIndex)) {
			problem.addBoundingConstraint(childIndex, 0, 100);
		}
		List<Term> termList = new LinkedList<Term>();
		termList.add(new Term(1d, parentIndex));
		termList.add(new Term(-1d, childIndex));
		problem.addEqualityConstraint(new LinearConstraint(termList, 0, Comparator.Equal));
	}

	private void addRefinementsBigM(Actor act) {
		Iterator<Refinement> refinementIterator = act.getRefinementList().values().iterator();

		while (refinementIterator.hasNext()) {
			Refinement ref = refinementIterator.next();
			// dada las restricciones del modelo, los refinements solo pueden ser de uno de
			// los dos tipos.
			if (!ref.getAndRefinements().isEmpty()) {
				if (ref.getAndRefinements().size() == 1) {
					addUnaryRefinement(ref);
				} else {
					addMinConstraint(ref);
				}
			} else {
				if (ref.getOrRefinements().size() == 1) {
					addUnaryRefinement(ref);
				} else {
					addMaxConstraint(ref);
				}
			}
		}

	}

	private void addContributions(Actor act) {
		Iterator<String> keyContIterator = act.getContributionList().keySet().iterator();
		List<LinearConstraint> res = new LinkedList<LinearConstraint>();
		List<Term> termList = new LinkedList<Term>();
		while (keyContIterator.hasNext()) {
			Contribution contribution = act.getContributionList().get(keyContIterator.next());
			// se busca el índice del objetivo contribución, si es que existe.
			int qualityIndex = problem.getIndex(contribution.getTarget().getId());
			if (!problem.isBounded(qualityIndex)) {
				problem.addBoundingConstraint(qualityIndex, 0, 100);
			}
			int index;
			// make
			List<IntentionalElement> contList = contribution.getMakeList();
			for (int i = 0; i < contList.size(); i++) {
				index = problem.getIndex(contList.get(i).getId());
				if (!problem.isBounded(index)) {
					problem.addBoundingConstraint(index, 0, 100);
				}
				termList.add(new Term(-0.75d, index));
			}
			// help
			contList = contribution.getHelpList();
			for (int i = 0; i < contList.size(); i++) {
				index = problem.getIndex(contList.get(i).getId());
				if (!problem.isBounded(index)) {
					problem.addBoundingConstraint(index, 0, 100);
				}
				termList.add(new Term(-0.25d, index));
			}
			// hurt
			contList = contribution.getHurtList();
			for (int i = 0; i < contList.size(); i++) {
				index = problem.getIndex(contList.get(i).getId());
				if (!problem.isBounded(index)) {
					problem.addBoundingConstraint(index, 0, 100);
				}
				termList.add(new Term(0.25d, index));
			}
			// break
			contList = contribution.getBreakList();
			for (int i = 0; i < contList.size(); i++) {
				index = problem.getIndex(contList.get(i).getId());
				if (!problem.isBounded(index)) {
					problem.addBoundingConstraint(index, 0, 100);
				}
				termList.add(new Term(0.75d, index));
			}
			// normalización de valores
			/*Double maxQuality = getMaxQuality(termList);
			Double factor = 100 / maxQuality;*/
			for (int i = 0; i < termList.size(); i++) {
				termList.get(i).setWeight(termList.get(i).getWeight()/termList.size());
			}
			termList.add(new Term(1d, qualityIndex));
			LinearConstraint toAdd = new LinearConstraint(termList, 50, Comparator.Equal);
			res.add(toAdd);
			termList = new LinkedList<Term>();
		}
		problem.addEqualityConstraintList(res);
	}

	private void addActorConstraint(Actor act) {
		// se obtienen los elementos ra�ces
		Iterator<String> keyIterator = act.getWants().keySet().iterator();
		List<IntentionalElement> rootElements = new LinkedList<IntentionalElement>();
		while (keyIterator.hasNext()) {
			IntentionalElement ie = act.getWants().get(keyIterator.next());
			if (act.isRootElement(ie.getId())) {
				rootElements.add(ie);
			}
		}
		// se genera el peso
		Double weight = -1d / rootElements.size();
		List<Term> termList = new LinkedList<Term>();
		// se obtiene el indice del agente
		int actorIndex = problem.getIndex(act.getId());
		if (!problem.isBounded(actorIndex)) {
			problem.addBoundingConstraint(actorIndex, 0, 100);
		}
		termList.add(new Term(1d, actorIndex));
		for (int i = 0; i < rootElements.size(); i++) {
			int index = problem.getIndex(rootElements.get(i).getId());
			if (!problem.isBounded(index)) {
				problem.addBoundingConstraint(index, 0, 100);
			}
			termList.add(new Term(weight, index));
		}
		LinearConstraint actorConstraint = new LinearConstraint(termList, 0, Comparator.Equal);
		problem.addEqualityConstraint(actorConstraint);
	}

	private void addDependencies(IStarModel ism) {
		Integer dependerEle, dependum, dependeeEle;

		for (int i = 0; i < ism.getDependencyList().size(); i++) {
			Dependency dep = ism.getDependencyList().get(i);
			// se asignan los índices
			// depender element
			dependerEle = problem.getIndex(dep.getDependerEle().getId());
			dependeeEle = problem.getIndex(dep.getDependeeEle().getId());
			dependum = problem.getIndex(dep.getDependum().getId());
			// se crean las constraints
			List<Term> termList = new LinkedList<Term>();
			termList.add(new Term(1d, dependerEle));
			termList.add(new Term(-1d, dependum));
			LinearConstraint lc1 = new LinearConstraint(termList, 0, Comparator.LowerOrEqual);
			problem.addConstraint(lc1);
			termList = new LinkedList<Term>();
			termList.add(new Term(1d, dependum));
			termList.add(new Term(-1d, dependeeEle));
			LinearConstraint lc2 = new LinearConstraint(termList, 0, Comparator.LowerOrEqual);
			problem.addConstraint(lc2);
			// si los elementos no están en la lista de boudings se actualizan
			if (!problem.isBounded(dependerEle)) {
				problem.addBoundingConstraint(dependerEle, 0, 100);
			}
			if (!problem.isBounded(dependeeEle)) {
				problem.addBoundingConstraint(dependeeEle, 0, 100);
			}
			if (!problem.isBounded(dependum)) {
				problem.addBoundingConstraint(dependum, 0, 100);
			}
		}
	}

	private Double getMaxQuality(List<Term> termList) {
		Double res = 0d;
		for (int i = 0; i < termList.size(); i++) {
			res = res + Math.abs(termList.get(i).getWeight()) * 100;
		}
		return res;
	}

	// genera el modelo de objetivos coloreado y etiquetado.
	public void generateLabelledGoalModel(String resFile, String inputGoalModel, String labelledGoalModel) {
		Map<String, Integer> satLevelMap = getGoalModelRes(resFile);
		BufferedReader reader = null;
		PrintWriter pw = null;

		try {
			File inputFile = new File(inputGoalModel);
			reader = new BufferedReader(new FileReader(inputFile));
			pw = new PrintWriter(new FileWriter(new File(labelledGoalModel)));
			String line;
			Integer satLevel = null;
			while ((line = reader.readLine()) != null) {
				// se escribe la línea en el fichero de salida
				if (line.contains("\"display\": {},")) {
					pw.println("\"display\": {");
				} else {
					pw.println(line);
				}
				if (line.contains("\"id\":")) {
					// obtenemos el identificador
					StringTokenizer tokenizer = new StringTokenizer(line);
					// el primer toke es "id":
					tokenizer.nextToken();
					// el segunto token es el id rodeado de comillas
					String id = tokenizer.nextToken();
					// le quitamos el caracter del principio y del final.ç
					id = id.substring(1, id.length() - 2);
					// hay registrado algún nivel de satisfacción para este elemento intecional
					if (satLevelMap.containsKey(id)) {
						satLevel = satLevelMap.get(id);
					} else {
						satLevel = null;
					}
				} else if (line.contains("\"customProperties\"") && satLevel != null) {
					line = reader.readLine();
					while (line.endsWith(",")) {
						pw.println(line);
						line = reader.readLine();
					}
					pw.println(line + ",");
					pw.println("\t\t    \"satLevel\": " + satLevel);
					// coloreamos el documento
				} else if (line.contains("display")) {
					modifyDisplayInformation(reader, pw, satLevelMap, line);
					// cuando el programa vuelve de esta rutina ha pintado la línea "tool":
					// "pistar.2.1.0",
				}

			}
			pw.println("");
		} catch (IOException e) {
			e.printStackTrace();
		} finally {
			if (reader != null)
				try {
					reader.close();
					pw.close();
				} catch (IOException e) {
					e.printStackTrace();
				}
		}
	}

	// Devuelve el nivel de satisfacción del elemento intencional identificado con
	// el String
	private Map<String, Integer> getGoalModelRes(String file) {
		HashMap<String, Integer> res = new HashMap<String, Integer>();
		BufferedReader br;
		try {
			br = new BufferedReader(new FileReader(file));
			String texto = br.readLine();
			// cada posición de la lista resList se corresponde al valor de la variable
			// guardada en esa posición.
			HashMap<Integer, Integer> resList = new HashMap<Integer, Integer>();// <Index,Value>
			int index = 0;
			while (texto != null && index < problem.getVariables().size()) {
				if (texto.startsWith("-")) {
					texto = texto.substring(1);
				}
				Double number = Double.parseDouble(texto);
				Integer var = problem.getVariables().get(index);
				resList.put(var, number.intValue());
				texto = br.readLine();
				index++;
			}
			for (int j = 0; j < problem.getVariables().size(); j++) {
				// Se extrae el nombre del objeto en su estructura.
				// Object name = problem.getMIDToName().get(problem.getVariables().get(j));
				Object name = problem.getNameFromID(problem.getVariables().get(j));
				if (name instanceof String) {
					// se obtiene el elemento intencional
					IStarEntity entity = model.getEntity((String) name);
					if (entity != null) {
						res.put(entity.getId(), resList.get(problem.getVariables().get(j)));
					}
				}
			}
		} catch (IOException e) {
			e.printStackTrace();
		}
		return res;
	}

	private String generateColorLabel(Integer satLevel) {
		String res = "";

		if (satLevel == 0) {
			res = "\t \"backgroundColor\": \"#FA1805\"";// rojo
		} else if (satLevel > 0 && satLevel <= 25) {
			res = "\t \"backgroundColor\": \"#BC5722\"";// naranja oscuro
		} else if (satLevel > 25 && satLevel < 50) {
			res = "\t \"backgroundColor\": \"#FF762E\"";// naranja claro
		} else if (satLevel == 50) {
			res = "\t \"backgroundColor\": \"#FFFFFF\"";
		} else if (satLevel > 50 && satLevel <= 75) {
			res = "\t \"backgroundColor\": \"#F5FF9F\"";// amarillo claro
		} else if (satLevel > 75 && satLevel <= 99) {
			res = "\t \"backgroundColor\": \"#D8FF22\"";// amarillo oscuro
		} else {
			res = "\t \"backgroundColor\": \"#77FF12 \"";// verde
		}

		return res;
	}

	private void modifyDisplayInformation(BufferedReader reader, PrintWriter printer, Map<String, Integer> satLevelMap,
			String lastLine) {
		Integer satLevel = null;
		List<String> custElem = new LinkedList<String>();
		try {
			String line = reader.readLine();
			String prevLine = new StringTokenizer(line).nextToken();
			// lo primero que lee esta función es siempre un identificador
			if (!lastLine.contains("\"display\": {},")) {
				while (!prevLine.equals("}") || !line.contains("},")) {
					if (line.contains("}")) {
						if (prevLine.contains("\"y\":")) {
							printer.println(line);
						} else {
							printer.println("\t },");
						}
					} else {
						if (!line.contains("backgroundColor"))
							printer.println(line);
					}
					if (line.contains(": {")) {
						// se extrae el identificador.
						StringTokenizer tokenizer = new StringTokenizer(line);
						String id = tokenizer.nextToken();
						id = id.substring(1, id.length() - 2);
						// ¿Hay un valor de satisfacción asociado a este id?
						if (satLevelMap.containsKey(id)) {
							custElem.add(id);
							satLevel = satLevelMap.get(id);
							printer.println(generateColorLabel(satLevel) + ",");
						}
					}
					prevLine = new StringTokenizer(line).nextToken();
					line = reader.readLine();
				}
			}
			// hemos llegado al final de la sección display, pero aún no hemos escrito el
			// caracter que la cierra
			// añadimos los elementos de los que no hemos proporcionado información de
			// representación.
			List<String> keyList = new LinkedList<String>();
			keyList.addAll(satLevelMap.keySet());
			List<String> pendingKeys = new LinkedList<String>();// Lista de elementos que tenemos que colorear
			for (int i = 0; i < keyList.size(); i++) {
				if (!custElem.contains(keyList.get(i))) {
					pendingKeys.add(keyList.get(i));
				}
			}
			for (int i = 0; i < pendingKeys.size() - 1; i++) {
				printer.println('"' + pendingKeys.get(i) + '"' + ": {");
				printer.println(generateColorLabel(satLevelMap.get(pendingKeys.get(i))));
				printer.println("},");
			}
			// se imprime el último elemento, que tiene que tener un cierre sin ,
			printer.println('"' + pendingKeys.get(pendingKeys.size() - 1) + '"' + ": {");
			printer.println(generateColorLabel(satLevelMap.get(pendingKeys.get(pendingKeys.size() - 1))));
			printer.println("}");
			// se cierra la sección display
			printer.println("},");
			// se pinta la línea de tool y el antes de salir.
			line = reader.readLine();
			printer.println(line);
		} catch (IOException e) {
			e.printStackTrace();
		}
	}

	public void setEveryActorObjectiveFunction() {
		HashMap<String, Actor> actorList = model.getActorList();
		Iterator<String> actorIterator = actorList.keySet().iterator();
		List<Integer> actorIndexList = new LinkedList<Integer>();

		while (actorIterator.hasNext()) {
			Actor actor = actorList.get(actorIterator.next());
			if (actor instanceof Agent) {
				// no hacemos nada...
			} else {
				Integer actorIndex = problem.getIndex(actor.getId());// .get(actor.getId());
				actorIndexList.add(actorIndex);
			}
		}
		Double weight = (1d / actorIndexList.size());
		// se generan los términos
		List<Term> terms = new LinkedList<Term>();
		for (int i = 0; i < actorIndexList.size(); i++) {
			terms.add(new Term(weight, actorIndexList.get(i)));
		}
		// se genera la función objetivo
		problem.setObjectiveFunction(terms);
	}

	public HashMap<String, Actor> getActorMap() {
		return model.getActorList();
	}

	// El nivel de satisfacción de un agente se mide como la suma ponderada de sus
	// elementos raíz -> por defecto es un problema de maximización
	public void setObjectiveFunctionForAgent(String id) {
		// 1. localizar al agente
		Actor actor = model.getActor(id);
		// 2. Localizar el índice de la variable que representa su satisfacción en el
		// modelo
		Integer actorIndex = problem.getID(actor.getId());
		List<Term> terms = new LinkedList<Term>();
		terms.add(new Term(1d, actorIndex));
		// 3. Generamos la función objetivo
		problem.setObjectiveFunction(terms);
	}

}
